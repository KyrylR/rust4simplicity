// SPDX-License-Identifier: MIT OR Apache-2.0

//! Frame callbacks and consensus tail calls share the same iterative traversal.
//! Read frames grow up from bit zero, write frames down from the other end.
//! A tail call consumes its read frame before the caller moves the next one.

use simplicity_core::admission::{VISIT_EXEC, VISIT_LEFT, VISIT_RIGHT};
use simplicity_core::bit_machine::Frame;

use super::*;
use crate::{node::Inner, types::CompleteBound};

pub(super) struct Limits {
    pub cells: u32,
    pub frames: usize,
    pub cost: u32,
}

impl Limits {
    pub fn for_program(program: &RedeemNode) -> Self {
        let arrow = program.arrow();
        let bounds = program.bounds();
        let io = arrow.source.bit_width() + arrow.target.bit_width();
        Self {
            cells: (io + bounds.extra_cells) as u32,
            frames: bounds.extra_frames + crate::analysis::IO_EXTRA_FRAMES,
            cost: bounds.cost.0,
        }
    }
}

impl BitMachine {
    pub(super) fn trace<T: ExecTracker>(
        &mut self,
        arena: &Arena<'_>,
        run: &Run<'_>,
        tracker: &mut T,
        mask: &mut [u8],
        limits: Limits,
    ) -> Result<Value, ExecutionError> {
        use Step::*;

        let node_at = |i: u32| arena.source.get(i as usize).copied().ok_or(INVALID);
        let root = arena.source.len().checked_sub(1).ok_or(INVALID)? as u32;
        let target = &node_at(root)?.arrow().target;
        let output_width = target.bit_width() as u32;
        let output_start = limits.cells.checked_sub(output_width).ok_or(INVALID)?;
        let input_frame = frame(0, self.input_width);
        let output_frame = frame(output_start, output_width);
        let mut frames = Frames::new(limits.frames, input_frame, output_frame)?;
        self.data.resize((limits.cells as usize).div_ceil(8), 0);
        let data = &mut self.data;

        // Each charged node schedules at most one continuation.
        // A fail leaf costs zero and terminates the run.
        // Active calls form a path in the DAG.
        let calls = limits.cost / simplicity_core::analysis::COST_OVERHEAD + 1;
        let observe = tracker.needs_frames();
        let mut remaining = 2 * calls;
        let mut stack = Vec::with_capacity(arena.nodes.len().min(calls as usize));
        stack.push(Call(root, false));

        while let Some(step) = stack.pop() {
            remaining = remaining
                .checked_sub(1)
                .ok_or(LimitError::MaxStepsExceeded)?;
            let (i, tail) = match step {
                Call(i, tail) => (i, tail),
                Restore(cursor) => {
                    frames.read()?.cursor = cursor;
                    continue;
                }
                Move(left, right, prefix) => {
                    frames.move_frame(data, &node_at(left)?.arrow().target, observe)?;
                    frames.copy(data, prefix)?;
                    advance(frames.read()?, prefix)?;
                    (right, true)
                }
            };

            let node = node_at(i)?;
            let inner = node.inner();
            let row = arena.nodes.get(i as usize).ok_or(INVALID)?;
            let (input, output) = (*frames.read()?, *frames.write()?);
            let arrow = node.arrow();
            if arrow.source.bit_width() > (input.end - input.cursor) as usize
                || arrow.target.bit_width() > (output.end - output.cursor) as usize
            {
                return Err(INVALID);
            }
            let width = arrow.target.bit_width() as u32;

            let mut flags = VISIT_EXEC;
            let mut jet_result = Ok(());
            match inner {
                Inner::Unit => {}
                Inner::Iden => frames.copy(data, width)?,
                Inner::InjL(_) | Inner::InjR(_) => {
                    let right = matches!(inner, Inner::InjR(_));
                    let (a, b) = arrow.target.as_sum().ok_or(INVALID)?;
                    let pad = if right { a.pad_right(b) } else { a.pad_left(b) };
                    machine::set_bit(data, output.cursor, right.into()).map_err(|_| INVALID)?;
                    advance(frames.write()?, 1 + pad as u32)?;
                    stack.push(Call(row.left, tail));
                }
                Inner::Pair(..) => stack.extend([Call(row.right, tail), Call(row.left, false)]),
                Inner::Comp(left, _) => {
                    frames.push(left.arrow().target.bit_width() as u32)?;
                    stack.extend([Move(row.left, row.right, 0), Call(row.left, tail)]);
                }
                Inner::Disconnect(left, right) => {
                    // Moving the augmented frame may overwrite the input.
                    // Always deliver this visit here, even if the tracker changed its frame preference.
                    tracker.visit_node(node, frame_iter(data, input), NodeOutput::NonTerminal);
                    let prefix = frames.disconnect(data, left, right, tail, observe)?;
                    stack.extend([Move(row.left, row.right, prefix), Call(row.left, true)]);
                }
                Inner::Take(_) => stack.push(Call(row.left, tail)),
                Inner::Drop(_) | Inner::Case(..) | Inner::AssertL(..) | Inner::AssertR(..) => {
                    let (skip, child, branch) = select_child(node, row, data, input.cursor)?;
                    flags |= branch;
                    advance(frames.read()?, skip)?;
                    if !tail {
                        stack.push(Restore(input.cursor));
                    }
                    stack.push(Call(child, tail));
                }
                Inner::Word(_) => frames.write_bits(data, &arena.words, row.left, width)?,
                Inner::Witness(_) if width != row.right => return Err(INVALID),
                Inner::Witness(_) => frames.write_bits(data, &arena.bits, row.left, width)?,
                Inner::Jet(_) => {
                    jet_result = run
                        .exec(row.aux0, data, input.cursor, output.cursor)
                        .map(|_| ());
                    advance(frames.write()?, width)?;
                }
                Inner::Fail(entropy) => return Err(ExecutionError::ReachedFailNode(*entropy)),
            }

            if let Some(slot) = mask.get_mut(i as usize) {
                *slot |= flags;
            }

            let reports_output = match inner {
                // Disconnect already reported its input before the move.
                Inner::Disconnect(..) => continue,
                Inner::Unit | Inner::Iden | Inner::Witness(_) | Inner::Jet(_) => true,
                _ => false,
            };
            if observe {
                let out = match &jet_result {
                    Err(_) => NodeOutput::JetFailed,
                    Ok(()) if reports_output => {
                        transfer(data, output.cursor, output.cursor, &arrow.target)?;
                        NodeOutput::Success(frame_iter(data, output))
                    }
                    Ok(()) => NodeOutput::NonTerminal,
                };
                tracker.visit_node(node, frame_iter(data, input), out);
            }

            jet_result?;
            // A word consumes its input like other leaves but reports NonTerminal.
            if tail && (reports_output || matches!(inner, Inner::Word(_))) {
                frames.pop()?;
            }
        }

        if frames.read != 0
            || frames.write != limits.frames - 1
            || frames.write()?.cursor != limits.cells
        {
            return Err(INVALID);
        }

        self.output(output_start, target)
    }
}

// Copy live fields toward lower addresses, possibly in place.
// Clear absent sum payloads a byte at a time.
pub(super) fn transfer(
    data: &mut [u8],
    src: u32,
    dst: u32,
    root: &Final,
) -> Result<(), ExecutionError> {
    // Only pending right siblings need a stack, so a chain of sums needs no allocation.
    let mut pending = Vec::new();
    let mut current = Some((0, root));

    while let Some((offset, field)) = current {
        let ty = field.type_skip().map_or(field, Arc::as_ref);
        let (from, to) = (src + offset, dst + offset);
        current = match ty.bound() {
            _ if !ty.has_padding() => {
                if from != to {
                    machine::copy_bits(data, from, to, ty.bit_width() as u32)
                        .map_err(|_| INVALID)?;
                }
                pending.pop()
            }
            CompleteBound::Product(left, right) => {
                pending.push((offset + left.bit_width() as u32, right.as_ref()));
                Some((offset, left))
            }
            CompleteBound::Sum(left, right) => {
                let tag = machine::get_bit(data, from).map_err(|_| INVALID)?;
                machine::set_bit(data, to, tag).map_err(|_| INVALID)?;
                let child = if tag == 0 { left } else { right };
                let skip = (ty.bit_width() - child.bit_width()) as u32;
                clear(data, to + 1, to + skip)?;
                Some((offset + skip, child))
            }
            CompleteBound::Unit => return Err(INVALID),
        };
    }

    Ok(())
}

enum Step {
    /// A tail call owns the current read frame.
    Call(u32, bool),
    /// Move the left output, copy its prefix and tail-call the right child.
    Move(u32, u32, u32),
    Restore(u32),
}

struct Frames {
    slots: Vec<Frame>,
    read: usize,
    write: usize,
}

impl Frames {
    fn new(count: usize, input: Frame, output: Frame) -> Result<Self, ExecutionError> {
        if count < 2 || output.start < input.end {
            return Err(INVALID);
        }

        let mut slots = vec![frame(0, 0); count];
        slots[0] = input;
        slots[count - 1] = output;

        Ok(Self {
            slots,
            read: 0,
            write: count - 1,
        })
    }

    fn read(&mut self) -> Result<&mut Frame, ExecutionError> {
        self.slots.get_mut(self.read).ok_or(INVALID)
    }

    fn write(&mut self) -> Result<&mut Frame, ExecutionError> {
        self.slots.get_mut(self.write).ok_or(INVALID)
    }

    fn push(&mut self, width: u32) -> Result<(), ExecutionError> {
        let start = self.write()?.start.checked_sub(width).ok_or(INVALID)?;
        if start < self.read()?.end || self.write <= self.read + 1 {
            return Err(INVALID);
        }

        self.write -= 1;
        *self.write()? = frame(start, width);
        Ok(())
    }

    fn pop(&mut self) -> Result<(), ExecutionError> {
        self.read = self.read.checked_sub(1).ok_or(INVALID)?;
        Ok(())
    }

    fn move_frame(
        &mut self,
        data: &mut [u8],
        ty: &Final,
        observe: bool,
    ) -> Result<(), ExecutionError> {
        let write = *self.write()?;
        let width = write.end.checked_sub(write.start).ok_or(INVALID)?;
        let start = self.read()?.end;
        if write.cursor != write.end || start > write.start || ty.bit_width() != width as usize {
            return Err(INVALID);
        }

        // Only observers can see absent payloads.
        if observe {
            transfer(data, write.start, start, ty)?;
        } else if write.start != start {
            machine::copy_bits(data, write.start, start, width).map_err(|_| INVALID)?;
        }

        self.read += 1;
        self.write += 1;
        *self.read()? = frame(start, width);
        Ok(())
    }

    fn copy(&mut self, data: &mut [u8], n: u32) -> Result<(), ExecutionError> {
        let mut read = *self.read()?;
        let write = self.write()?;
        let (src, dst) = (read.cursor, write.cursor);

        advance(&mut read, n)?;
        advance(write, n)?;
        machine::copy_bits(data, src, dst, n).map_err(|_| INVALID)
    }

    fn write_bits(
        &mut self,
        data: &mut [u8],
        bits: &[u8],
        offset: u32,
        width: u32,
    ) -> Result<(), ExecutionError> {
        let write = self.write()?;
        machine::copy_from_buf(data, write.cursor, bits, offset, width).map_err(|_| INVALID)?;
        advance(write, width)
    }

    // Prepend the right CMR to the input and reserve the left output.
    // The caller takes the prefix of the left output and the right child takes the rest.
    fn disconnect(
        &mut self,
        data: &mut [u8],
        left: &RedeemNode,
        right: &RedeemNode,
        tail: bool,
        observe: bool,
    ) -> Result<u32, ExecutionError> {
        let arrow = left.arrow();
        let src = arrow.source.bit_width() as u32;
        let tgt = arrow.target.bit_width() as u32;
        let prefix = tgt
            .checked_sub(right.arrow().source.bit_width() as u32)
            .ok_or(INVALID)?;

        self.push(src)?;
        machine::write_bytes_bits(data, self.write()?.cursor, right.cmr().as_ref())
            .map_err(|_| INVALID)?;
        advance(self.write()?, 256)?;
        self.copy(data, src.checked_sub(256).ok_or(INVALID)?)?;

        if tail {
            self.pop()?;
        }
        self.move_frame(data, &arrow.source, observe)?;
        self.push(tgt)?;

        Ok(prefix)
    }
}

fn advance(f: &mut Frame, n: u32) -> Result<(), ExecutionError> {
    f.cursor = f
        .cursor
        .checked_add(n)
        .filter(|&c| c <= f.end)
        .ok_or(INVALID)?;
    Ok(())
}

// Only clear the selected gap, preserving neighbouring bits in both boundary bytes.
fn clear(data: &mut [u8], mut start: u32, end: u32) -> Result<(), ExecutionError> {
    while start < end && !start.is_multiple_of(8) {
        machine::set_bit(data, start, 0).map_err(|_| INVALID)?;
        start += 1;
    }
    if start >= end {
        return Ok(());
    }

    data.get_mut((start / 8) as usize..(end / 8) as usize)
        .ok_or(INVALID)?
        .fill(0);
    for i in end & !7..end {
        machine::set_bit(data, i, 0).map_err(|_| INVALID)?;
    }

    Ok(())
}

// Return the input shift, child index and branch flag before changing any frame.
fn select_child(
    node: &RedeemNode,
    row: &simplicity_core::node::Node,
    data: &[u8],
    cursor: u32,
) -> Result<(u32, u32, u8), ExecutionError> {
    let (first, _) = node.arrow().source.as_product().ok_or(INVALID)?;
    if matches!(node.inner(), Inner::Drop(_)) {
        return Ok((first.bit_width() as u32, row.left, 0));
    }

    let (a, b) = first.as_sum().ok_or(INVALID)?;
    let right = machine::get_bit(data, cursor).map_err(|_| INVALID)? != 0;

    match (node.inner(), right) {
        (Inner::AssertL(_, cmr), true) | (Inner::AssertR(cmr, _), false) => {
            Err(ExecutionError::ReachedPrunedBranch(*cmr))
        }
        (_, false) => Ok((1 + a.pad_left(b) as u32, row.left, VISIT_LEFT)),
        (_, true) => Ok((1 + a.pad_right(b) as u32, row.right, VISIT_RIGHT)),
    }
}
