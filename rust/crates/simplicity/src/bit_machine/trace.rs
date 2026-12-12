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
    fn new(
        count: usize,
        input_width: u32,
        output_start: u32,
        output_width: u32,
    ) -> Result<Self, ExecutionError> {
        if count < 2 || output_start < input_width {
            return Err(INVALID);
        }
        let mut slots = vec![frame(0, 0); count];
        slots[0] = frame(0, input_width);
        slots[count - 1] = frame(output_start, output_width);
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

enum Step {
    /// Evaluate `index`; `tail` means this call owns the active read frame.
    Go { index: u32, tail: bool },
    /// Move `left`'s write frame onto the read stack, copy `prefix` bits, and tail-call `right`.
    Move { left: u32, right: u32, prefix: u32 },
    /// Restore the active read frame's cursor after returning from a non-tail child.
    RestoreReadCursor(u32),
}

struct NodeContext<'a> {
    ip: &'a RedeemNode,
    row: &'a simplicity_core::node::Node,
    input: Frame,
    output: Frame,
    tail: bool,
}

struct BranchSelection {
    skip: u32,
    child: u32,
    visit_flag: u8,
}

enum StepOutcome {
    /// Non-terminal combinator pushed its continuation(s).
    Continue,
    /// Branch combinator (`Case`, `AssertL`, `AssertR`) took one side (`VISIT_LEFT` or `VISIT_RIGHT`).
    Branch(u8),
    /// `Disconnect` already notified the observer before moving its augmented input frame.
    Disconnect,
    /// Terminal combinator (`Unit`, `Iden`, `Witness`, or succeeding `Jet`) wrote its output frame.
    Terminal,
    /// `Word` wrote its output frame and ends a tail call, but observes as `NonTerminal`.
    Word,
    /// Jet failed; record the visit and notify the observer before propagating the error.
    JetFailed(JetFailed),
}

fn arena_node<'a>(arena: &Arena<'a>, index: u32) -> Result<&'a RedeemNode, ExecutionError> {
    arena.source.get(index as usize).copied().ok_or(INVALID)
}

fn check_frame_bounds(
    ty: &crate::types::FinalArrow,
    input: Frame,
    output: Frame,
) -> Result<(), ExecutionError> {
    if ty.source.bit_width() > (input.end - input.cursor) as usize
        || ty.target.bit_width() > (output.end - output.cursor) as usize
    {
        return Err(INVALID);
    }
    Ok(())
}

fn select_sum_branch(
    ctx: &NodeContext<'_>,
    data: &[u8],
) -> Result<BranchSelection, ExecutionError> {
    let (sum, _) = ctx.ip.arrow().source.as_product().ok_or(INVALID)?;
    let (left_ty, right_ty) = sum.as_sum().ok_or(INVALID)?;
    let is_right = machine::get_bit(data, ctx.input.cursor).map_err(|_| INVALID)? != 0;
    match (ctx.ip.inner(), is_right) {
        (Inner::AssertL(_, cmr), true) | (Inner::AssertR(cmr, _), false) => {
            Err(ExecutionError::ReachedPrunedBranch(*cmr))
        }
        (_, false) => Ok(BranchSelection {
            skip: (1 + left_ty.pad_left(right_ty)) as u32,
            child: ctx.row.left,
            visit_flag: VISIT_LEFT,
        }),
        (_, true) => Ok(BranchSelection {
            skip: (1 + left_ty.pad_right(right_ty)) as u32,
            child: ctx.row.right,
            visit_flag: VISIT_RIGHT,
        }),
    }
}

fn record_visit(mask: &mut [u8], index: u32, outcome: &StepOutcome) {
    if let Some(slot) = mask.get_mut(index as usize) {
        let branch_flag = match outcome {
            StepOutcome::Branch(flag) => *flag,
            _ => 0,
        };
        *slot |= VISIT_EXEC | branch_flag;
    }
}

struct Tracer<'a, 'n, 'r> {
    arena: &'a Arena<'n>,
    run: &'a Run<'r>,
    data: &'a mut [u8],
    frames: Frames,
    stack: Vec<Step>,
    observe: bool,
}

impl<'a, 'n, 'r> Tracer<'a, 'n, 'r> {
    fn resolve_step(&mut self, step: Step) -> Result<Option<(u32, bool)>, ExecutionError> {
        match step {
            Step::Go { index, tail } => Ok(Some((index, tail))),
            Step::RestoreReadCursor(cursor) => {
                self.frames.read()?.cursor = cursor;
                Ok(None)
            }
            Step::Move {
                left,
                right,
                prefix,
            } => {
                let left_target = &arena_node(self.arena, left)?.arrow().target;
                self.frames
                    .move_frame(self.data, left_target, self.observe)?;
                self.frames.copy(self.data, prefix)?;
                advance(self.frames.read()?, prefix)?;
                Ok(Some((right, true)))
            }
        }
    }

    fn exec_combinator<T: ExecTracker>(
        &mut self,
        ctx: &NodeContext<'_>,
        tracker: &mut T,
    ) -> Result<StepOutcome, ExecutionError> {
        let width = ctx.ip.arrow().target.bit_width() as u32;
        match ctx.ip.inner() {
            Inner::Unit => Ok(StepOutcome::Terminal),
            Inner::Iden => {
                self.frames.copy(self.data, width)?;
                Ok(StepOutcome::Terminal)
            }
            Inner::InjL(_) | Inner::InjR(_) => {
                self.step_inject(ctx)?;
                Ok(StepOutcome::Continue)
            }
            Inner::Pair(..) => {
                self.stack.extend([
                    Step::Go {
                        index: ctx.row.right,
                        tail: ctx.tail,
                    },
                    Step::Go {
                        index: ctx.row.left,
                        tail: false,
                    },
                ]);
                Ok(StepOutcome::Continue)
            }
            Inner::Comp(left, _) => {
                self.frames.push(left.arrow().target.bit_width() as u32)?;
                self.stack.extend([
                    Step::Move {
                        left: ctx.row.left,
                        right: ctx.row.right,
                        prefix: 0,
                    },
                    Step::Go {
                        index: ctx.row.left,
                        tail: ctx.tail,
                    },
                ]);
                Ok(StepOutcome::Continue)
            }
            Inner::Disconnect(left, right) => {
                self.step_disconnect(ctx, left, right, tracker)?;
                Ok(StepOutcome::Disconnect)
            }
            Inner::Take(_) => {
                self.stack.push(Step::Go {
                    index: ctx.row.left,
                    tail: ctx.tail,
                });
                Ok(StepOutcome::Continue)
            }
            Inner::Drop(_) => {
                let (first, _) = ctx.ip.arrow().source.as_product().ok_or(INVALID)?;
                self.push_shifted_read(
                    ctx.input.cursor,
                    first.bit_width() as u32,
                    ctx.row.left,
                    ctx.tail,
                )?;
                Ok(StepOutcome::Continue)
            }
            Inner::Case(..) | Inner::AssertL(..) | Inner::AssertR(..) => {
                let branch = select_sum_branch(ctx, self.data)?;
                self.push_shifted_read(ctx.input.cursor, branch.skip, branch.child, ctx.tail)?;
                Ok(StepOutcome::Branch(branch.visit_flag))
            }
            Inner::Witness(_) => {
                if width != ctx.row.right {
                    return Err(INVALID);
                }
                self.copy_constant_bits(&self.arena.bits, ctx.row.left, ctx.output.cursor, width)?;
                Ok(StepOutcome::Terminal)
            }
            Inner::Word(_) => {
                self.copy_constant_bits(&self.arena.words, ctx.row.left, ctx.output.cursor, width)?;
                Ok(StepOutcome::Word)
            }
            Inner::Jet(_) => {
                let result = self
                    .run
                    .exec(ctx.row.aux0, self.data, ctx.input.cursor, ctx.output.cursor)
                    .map(|_| ());
                advance(self.frames.write()?, width)?;
                match result {
                    Ok(()) => Ok(StepOutcome::Terminal),
                    Err(err) => Ok(StepOutcome::JetFailed(err)),
                }
            }
            Inner::Fail(entropy) => Err(ExecutionError::ReachedFailNode(*entropy)),
        }
    }

    fn step_inject(&mut self, ctx: &NodeContext<'_>) -> Result<(), ExecutionError> {
        let is_right = matches!(ctx.ip.inner(), Inner::InjR(_));
        let (left_ty, right_ty) = ctx.ip.arrow().target.as_sum().ok_or(INVALID)?;
        let pad = if is_right {
            left_ty.pad_right(right_ty)
        } else {
            left_ty.pad_left(right_ty)
        };
        machine::set_bit(self.data, ctx.output.cursor, is_right.into()).map_err(|_| INVALID)?;
        advance(self.frames.write()?, 1 + pad as u32)?;
        self.stack.push(Step::Go {
            index: ctx.row.left,
            tail: ctx.tail,
        });
        Ok(())
    }

    fn step_disconnect<T: ExecTracker>(
        &mut self,
        ctx: &NodeContext<'_>,
        left: &RedeemNode,
        right: &RedeemNode,
        tracker: &mut T,
    ) -> Result<(), ExecutionError> {
        // Observe before moving the augmented input frame, which can overwrite `ctx.input`.
        if self.observe {
            tracker.visit_node(
                ctx.ip,
                frame_iter(self.data, ctx.input),
                NodeOutput::NonTerminal,
            );
        }
        let arrow = left.arrow();
        let src_width = arrow.source.bit_width() as u32;
        let tgt_width = arrow.target.bit_width() as u32;
        let prefix = tgt_width
            .checked_sub(right.arrow().source.bit_width() as u32)
            .ok_or(INVALID)?;
        self.frames.push(src_width)?;
        machine::write_bytes_bits(self.data, self.frames.write()?.cursor, right.cmr().as_ref())
            .map_err(|_| INVALID)?;
        advance(self.frames.write()?, 256)?;
        self.frames
            .copy(self.data, src_width.checked_sub(256).ok_or(INVALID)?)?;
        if ctx.tail {
            self.frames.pop()?;
        }
        self.frames
            .move_frame(self.data, &arrow.source, self.observe)?;
        self.frames.push(tgt_width)?;
        self.stack.extend([
            Step::Move {
                left: ctx.row.left,
                right: ctx.row.right,
                prefix,
            },
            Step::Go {
                index: ctx.row.left,
                tail: true,
            },
        ]);
        Ok(())
    }

    fn push_shifted_read(
        &mut self,
        saved_cursor: u32,
        skip: u32,
        child: u32,
        tail: bool,
    ) -> Result<(), ExecutionError> {
        advance(self.frames.read()?, skip)?;
        if !tail {
            self.stack.push(Step::RestoreReadCursor(saved_cursor));
        }
        self.stack.push(Step::Go { index: child, tail });
        Ok(())
    }

    fn copy_constant_bits(
        &mut self,
        src: &[u8],
        src_offset: u32,
        dst_cursor: u32,
        width: u32,
    ) -> Result<(), ExecutionError> {
        machine::copy_from_buf(self.data, dst_cursor, src, src_offset, width)
            .map_err(|_| INVALID)?;
        advance(self.frames.write()?, width)
    }

    fn finish_step<T: ExecTracker>(
        &mut self,
        ctx: &NodeContext<'_>,
        outcome: StepOutcome,
        tracker: &mut T,
    ) -> Result<(), ExecutionError> {
        match outcome {
            StepOutcome::Continue | StepOutcome::Branch(_) => {
                if self.observe {
                    tracker.visit_node(
                        ctx.ip,
                        frame_iter(self.data, ctx.input),
                        NodeOutput::NonTerminal,
                    );
                }
            }
            StepOutcome::Disconnect => {}
            StepOutcome::Word => {
                if self.observe {
                    tracker.visit_node(
                        ctx.ip,
                        frame_iter(self.data, ctx.input),
                        NodeOutput::NonTerminal,
                    );
                }
                if ctx.tail {
                    self.frames.pop()?;
                }
            }
            StepOutcome::Terminal => {
                if self.observe {
                    transfer(
                        self.data,
                        ctx.output.cursor,
                        ctx.output.cursor,
                        &ctx.ip.arrow().target,
                    )?;
                    tracker.visit_node(
                        ctx.ip,
                        frame_iter(self.data, ctx.input),
                        NodeOutput::Success(frame_iter(self.data, ctx.output)),
                    );
                }
                if ctx.tail {
                    self.frames.pop()?;
                }
            }
            StepOutcome::JetFailed(err) => {
                if self.observe {
                    tracker.visit_node(
                        ctx.ip,
                        frame_iter(self.data, ctx.input),
                        NodeOutput::JetFailed,
                    );
                }
                return Err(err.into());
            }
        }
        Ok(())
    }

    fn check_finished(&mut self, frame_count: usize, cells: u32) -> Result<(), ExecutionError> {
        if self.frames.read != 0
            || self.frames.write != frame_count - 1
            || self.frames.write()?.cursor != cells
        {
            return Err(INVALID);
        }
        Ok(())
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
        let root = arena.source.len().checked_sub(1).ok_or(INVALID)? as u32;
        let target = &arena_node(arena, root)?.arrow().target;
        let output_width = target.bit_width() as u32;
        let output_start = limits.cells.checked_sub(output_width).ok_or(INVALID)?;
        let frames = Frames::new(limits.frames, self.input_width, output_start, output_width)?;
        self.data.resize((limits.cells as usize).div_ceil(8), 0);

        // Each charged node schedules at most one continuation. A fail leaf
        // costs zero and terminates the run. Active calls form a path in the DAG.
        let calls = limits.cost / simplicity_core::analysis::COST_OVERHEAD + 1;
        let mut remaining = 2 * calls;
        let mut tracer = Tracer {
            arena,
            run,
            data: &mut self.data,
            frames,
            stack: Vec::with_capacity(arena.nodes.len().min(calls as usize)),
            observe: tracker.needs_frames(),
        };
        tracer.stack.push(Step::Go {
            index: root,
            tail: false,
        });

        while let Some(step) = tracer.stack.pop() {
            remaining = remaining
                .checked_sub(1)
                .ok_or(LimitError::MaxStepsExceeded)?;
            let Some((index, tail)) = tracer.resolve_step(step)? else {
                continue;
            };

            let ip = arena_node(arena, index)?;
            let row = arena.nodes.get(index as usize).ok_or(INVALID)?;
            let (input, output) = (*tracer.frames.read()?, *tracer.frames.write()?);
            check_frame_bounds(ip.arrow(), input, output)?;

            let ctx = NodeContext {
                ip,
                row,
                input,
                output,
                tail,
            };
            let outcome = tracer.exec_combinator(&ctx, tracker)?;
            record_visit(mask, index, &outcome);
            tracer.finish_step(&ctx, outcome, tracker)?;
        }

        tracer.check_finished(limits.frames, limits.cells)?;
        self.output(output_start, target)
    }
}
