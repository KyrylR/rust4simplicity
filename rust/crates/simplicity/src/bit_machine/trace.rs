// SPDX-License-Identifier: MIT OR Apache-2.0

//! Frame callbacks and consensus tail calls share the same iterative traversal.
//! Read frames grow up from bit zero, write frames down from the other end.
//! A tail call consumes its read frame before the caller moves the next one.

use super::*;
use crate::node::Inner;
use admission::{VISIT_EXEC, VISIT_LEFT, VISIT_RIGHT};
use machine::Frame;

pub(super) struct Limits {
    pub cells: u32,
    pub frames: usize,
    pub cost: u32,
}

impl Limits {
    pub fn for_program(p: &RedeemNode) -> Self {
        let b = p.bounds();
        Self {
            cells: (p.arrow().source.bit_width() + p.arrow().target.bit_width() + b.extra_cells)
                as u32,
            frames: b.extra_frames + crate::analysis::IO_EXTRA_FRAMES,
            cost: b.cost.0,
        }
    }
}

// Only clear the selected gap, preserving neighbouring bits in both boundary bytes.
fn clear(data: &mut [u8], mut start: u32, end: u32) -> Result<(), ExecutionError> {
    while start < end && !start.is_multiple_of(8) {
        machine::set_bit(data, start, 0).map_err(|_| INVALID)?;
        start += 1;
    }
    if start < end {
        data.get_mut((start / 8) as usize..(end / 8) as usize)
            .ok_or(INVALID)?
            .fill(0);
        for i in end & !7..end {
            machine::set_bit(data, i, 0).map_err(|_| INVALID)?;
        }
    }
    Ok(())
}

// Move toward lower addresses (possibly in place). Copy only live fields and
// zero absent sum payloads. A wide absent arm takes no per-bit traversal.
pub(super) fn transfer(
    data: &mut [u8],
    src: u32,
    dst: u32,
    ty: &Final,
) -> Result<(), ExecutionError> {
    let mut todo = Vec::new();
    let mut current = Some((0, ty));
    while let Some((offset, ty)) = current {
        let ty = ty.type_skip().map_or(ty, Arc::as_ref);
        let (s, d) = (src + offset, dst + offset);
        if !ty.has_padding() {
            if s != d {
                machine::copy_bits(data, s, d, ty.bit_width() as u32).map_err(|_| INVALID)?;
            }
        } else if let Some((l, r)) = ty.as_product() {
            todo.extend([(offset + l.bit_width() as u32, r.as_ref()), (offset, l)]);
        } else {
            let (l, r) = ty.as_sum().ok_or(INVALID)?;
            let tag = machine::get_bit(data, s).map_err(|_| INVALID)?;
            machine::set_bit(data, d, tag).map_err(|_| INVALID)?;
            let child = if tag == 0 { l } else { r };
            let skip = (ty.bit_width() - child.bit_width()) as u32;
            clear(data, d + 1, d + skip)?;
            todo.push((offset + skip, child));
        }
        current = todo.pop();
    }
    Ok(())
}

struct Frames {
    slots: Vec<Frame>,
    read: usize,
    write: usize,
}

fn advance(f: &mut Frame, n: u32) -> Result<(), ExecutionError> {
    f.cursor = f
        .cursor
        .checked_add(n)
        .filter(|&c| c <= f.end)
        .ok_or(INVALID)?;
    Ok(())
}

impl Frames {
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
        let w = *self.write()?;
        let start = self.read()?.end;
        if w.cursor != w.end || start > w.start || ty.bit_width() != (w.end - w.start) as usize {
            return Err(INVALID);
        }
        // Only observers can see absent payloads. Execution skips them.
        if observe {
            transfer(data, w.start, start, ty)?;
        } else if w.start != start {
            machine::copy_bits(data, w.start, start, w.end - w.start).map_err(|_| INVALID)?;
        }
        self.read += 1;
        self.write += 1;
        *self.read()? = frame(start, w.end - w.start);
        Ok(())
    }

    fn copy(&mut self, data: &mut [u8], n: u32) -> Result<(), ExecutionError> {
        let mut r = *self.read()?;
        let w = self.write()?;
        let (src, dst) = (r.cursor, w.cursor);
        advance(&mut r, n)?;
        advance(w, n)?;
        machine::copy_bits(data, src, dst, n).map_err(|_| INVALID)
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
        enum Step {
            Go(u32, bool),
            Move(u32, u32, u32),
            Back(u32),
        }
        let node = |i: u32| arena.source.get(i as usize).copied().ok_or(INVALID);
        let root = arena.source.len().checked_sub(1).ok_or(INVALID)? as u32;
        let target = &node(root)?.arrow().target;
        let width = target.bit_width() as u32;
        let start = limits.cells.checked_sub(width).ok_or(INVALID)?;
        if limits.frames < 2 || start < self.input_width {
            return Err(INVALID);
        }
        self.data.resize((limits.cells as usize).div_ceil(8), 0);
        let data = &mut self.data;
        let mut frames = Frames {
            slots: vec![frame(0, 0); limits.frames],
            read: 0,
            write: limits.frames - 1,
        };
        *frames.read()? = frame(0, self.input_width);
        *frames.write()? = frame(start, width);

        // Each charged node schedules at most one continuation. A fail leaf
        // costs zero and terminates the run. Active calls form a path in the DAG.
        let calls = limits.cost / simplicity_core::analysis::COST_OVERHEAD + 1;
        let observe = tracker.needs_frames();
        let mut remaining = 2 * calls;
        let mut stack = Vec::with_capacity(arena.nodes.len().min(calls as usize));
        stack.push(Step::Go(root, false));
        while let Some(step) = stack.pop() {
            remaining = remaining
                .checked_sub(1)
                .ok_or(LimitError::MaxStepsExceeded)?;
            let (i, tail) = match step {
                Step::Go(i, tail) => (i, tail),
                Step::Back(cursor) => {
                    frames.read()?.cursor = cursor;
                    continue;
                }
                Step::Move(left, right, prefix) => {
                    frames.move_frame(data, &node(left)?.arrow().target, observe)?;
                    frames.copy(data, prefix)?;
                    advance(frames.read()?, prefix)?;
                    (right, true)
                }
            };
            let ip = node(i)?;
            let row = arena.nodes.get(i as usize).ok_or(INVALID)?;
            let (l, r) = (row.left, row.right);
            let (input, output) = (*frames.read()?, *frames.write()?);
            let ty = ip.arrow();
            if ty.source.bit_width() > (input.end - input.cursor) as usize
                || ty.target.bit_width() > (output.end - output.cursor) as usize
            {
                return Err(INVALID);
            }
            let width = ty.target.bit_width() as u32;
            let mut flags = VISIT_EXEC;
            let terminal = matches!(
                ip.inner(),
                Inner::Unit | Inner::Iden | Inner::Witness(_) | Inner::Word(_) | Inner::Jet(_)
            );
            let mut result = Ok(());
            match ip.inner() {
                Inner::Unit => {}
                Inner::Iden => frames.copy(data, width)?,
                Inner::InjL(_) | Inner::InjR(_) => {
                    let right = matches!(ip.inner(), Inner::InjR(_));
                    let (a, b) = ty.target.as_sum().ok_or(INVALID)?;
                    let pad = if right { a.pad_right(b) } else { a.pad_left(b) };
                    machine::set_bit(data, output.cursor, right.into()).map_err(|_| INVALID)?;
                    advance(frames.write()?, 1 + pad as u32)?;
                    stack.push(Step::Go(l, tail));
                }
                Inner::Pair(..) => stack.extend([Step::Go(r, tail), Step::Go(l, false)]),
                Inner::Comp(left, _) => {
                    frames.push(left.arrow().target.bit_width() as u32)?;
                    stack.extend([Step::Move(l, r, 0), Step::Go(l, tail)]);
                }
                Inner::Disconnect(left, right) => {
                    // Moving the augmented input can overwrite the old input.
                    tracker.visit_node(ip, frame_iter(data, input), NodeOutput::NonTerminal);
                    let arrow = left.arrow();
                    let src = arrow.source.bit_width() as u32;
                    let tgt = arrow.target.bit_width() as u32;
                    let prefix = tgt
                        .checked_sub(right.arrow().source.bit_width() as u32)
                        .ok_or(INVALID)?;
                    frames.push(src)?;
                    machine::write_bytes_bits(data, frames.write()?.cursor, right.cmr().as_ref())
                        .map_err(|_| INVALID)?;
                    advance(frames.write()?, 256)?;
                    frames.copy(data, src.checked_sub(256).ok_or(INVALID)?)?;
                    if tail {
                        frames.pop()?;
                    }
                    frames.move_frame(data, &arrow.source, observe)?;
                    frames.push(tgt)?;
                    stack.extend([Step::Move(l, r, prefix), Step::Go(l, true)]);
                }
                Inner::Take(_) => stack.push(Step::Go(l, tail)),
                Inner::Drop(_) | Inner::Case(..) | Inner::AssertL(..) | Inner::AssertR(..) => {
                    let (first, _) = ty.source.as_product().ok_or(INVALID)?;
                    let (skip, child) = if matches!(ip.inner(), Inner::Drop(_)) {
                        (first.bit_width(), l)
                    } else {
                        let (a, b) = first.as_sum().ok_or(INVALID)?;
                        let right = machine::get_bit(data, input.cursor).map_err(|_| INVALID)? != 0;
                        match (ip.inner(), right) {
                            (Inner::AssertL(_, cmr), true) | (Inner::AssertR(cmr, _), false) => {
                                return Err(ExecutionError::ReachedPrunedBranch(*cmr));
                            }
                            (_, false) => {
                                flags |= VISIT_LEFT;
                                (1 + a.pad_left(b), l)
                            }
                            (_, true) => {
                                flags |= VISIT_RIGHT;
                                (1 + a.pad_right(b), r)
                            }
                        }
                    };
                    advance(frames.read()?, skip as u32)?;
                    if !tail {
                        stack.push(Step::Back(input.cursor));
                    }
                    stack.push(Step::Go(child, tail));
                }
                Inner::Witness(_) | Inner::Word(_) => {
                    let bits = match ip.inner() {
                        Inner::Word(_) => &arena.words,
                        _ if width == r => &arena.bits,
                        _ => return Err(INVALID),
                    };
                    machine::copy_from_buf(data, output.cursor, bits, l, width)
                        .map_err(|_| INVALID)?;
                    advance(frames.write()?, width)?;
                }
                Inner::Jet(_) => {
                    result = run
                        .exec(row.aux0, data, input.cursor, output.cursor)
                        .map(|_| ());
                    advance(frames.write()?, width)?;
                }
                Inner::Fail(entropy) => return Err(ExecutionError::ReachedFailNode(*entropy)),
            }
            if let Some(slot) = mask.get_mut(i as usize) {
                *slot |= flags;
            }
            if observe && !matches!(ip.inner(), Inner::Disconnect(..)) {
                let out = if result.is_err() {
                    NodeOutput::JetFailed
                } else if terminal && !matches!(ip.inner(), Inner::Word(_)) {
                    transfer(data, output.cursor, output.cursor, &ty.target)?;
                    NodeOutput::Success(frame_iter(data, output))
                } else {
                    NodeOutput::NonTerminal
                };
                tracker.visit_node(ip, frame_iter(data, input), out);
            }
            result?;
            if terminal && tail {
                frames.pop()?;
            }
        }
        if frames.read != 0
            || frames.write != limits.frames - 1
            || frames.write()?.cursor != limits.cells
        {
            return Err(INVALID);
        }
        self.output(start, target)
    }
}
