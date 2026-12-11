//! Zero-allocation Bit Machine executing a node arena, matching
//! `BitMachine::exec` in `rust-simplicity/src/bit_machine/mod.rs` and
//! `translate` in `Spec/Translate.lean`.
//!
//! [`exec_into`] runs node `root_idx` with caller-owned buffers:
//!
//! - `cells`: the cell array, one bit per cell, MSB-first (cell `pos` is bit
//!   `7 - pos % 8` of byte `pos / 8`). Frames occupy `[0, cell_top)`
//!   contiguously and are freed in LIFO order. Skipped (padding) cells are
//!   left unwritten, as upstream does.
//! - `read_frames`, `write_frames`: the two frame stacks. Their combined live
//!   count (`runStateFrames` in `Spec/BitMachine.lean`) may not exceed the
//!   shorter of the two slices, so each needs
//!   [`total_frames`](crate::analysis::total_frames) slots.
//! - `call_stack`: pending [`CallStep`]s, the continuation of upstream's
//!   `CallStack`; it needs `max_stack` slots
//!   ([`NodeBounds`](crate::analysis::NodeBounds)).
//!
//! `cells` is sized by [`total_cells`](crate::analysis::total_cells):
//! `Spec/StaticAnalysis.lean` bounds the cells and frames of every run of
//! `translate` by `totalCells` and `totalFrames`. (A `witness` writes straight
//! into the active write frame, so the `|B|` extra cells that the analysis
//! counts for it, as upstream does, go unused.) Every run pops at most
//! `max_steps` call steps, so it terminates on any input, including cyclic
//! arenas.
//!
//! Every function is written for Hax/Charon/Aeneas extraction and binary-level
//! verification: every slice index is guarded immediately before access, and
//! there are no iterators, closures, recursion, generics, `?`, `unwrap`, or
//! heap allocation.

#![forbid(unsafe_code)]
#![allow(
    clippy::question_mark,
    reason = "explicit `match` keeps extraction free of `Try`/`FromResidual` calls"
)]
#![allow(
    clippy::too_many_arguments,
    reason = "arenas and machine buffers are passed as flat slices, never bundled behind pointers"
)]

use crate::node::{
    Node, NodeRoots, OP_ASSERTL, OP_ASSERTR, OP_CASE, OP_COMP, OP_DISCONNECT, OP_DROP, OP_FAIL,
    OP_IDEN, OP_INJL, OP_INJR, OP_JET, OP_PAIR, OP_TAKE, OP_UNIT, OP_WITNESS, OP_WORD,
};
use crate::types::{TY_PROD, TY_SUM, TyEntry};

/// [`CallStep::tag`]: run node `arg`.
pub const STEP_GOTO: u32 = 0;
/// [`CallStep::tag`]: move the active write frame to the read stack.
pub const STEP_MOVE_FRAME: u32 = 1;
/// [`CallStep::tag`]: drop the active read frame.
pub const STEP_DROP_FRAME: u32 = 2;
/// [`CallStep::tag`]: copy `arg` cells from the read to the write frame, then
/// advance the read cursor by `arg`.
pub const STEP_COPY_FWD: u32 = 3;
/// [`CallStep::tag`]: move the read cursor back by `arg`.
pub const STEP_BACK: u32 = 4;

/// A frame over the cells `[start, end)` with its cursor.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
#[repr(C)]
pub struct Frame {
    /// First cell.
    pub start: u32,
    /// Next cell to read, or to write.
    pub cursor: u32,
    /// One past the last cell.
    pub end: u32,
    /// Reserved, zero.
    pub _pad: u32,
}

/// One pending step of the call stack.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
#[repr(C)]
pub struct CallStep {
    /// `STEP_*` tag.
    pub tag: u32,
    /// Node index of [`STEP_GOTO`], cell count of [`STEP_COPY_FWD`] and
    /// [`STEP_BACK`], otherwise zero.
    pub arg: u32,
}

/// Bit Machine errors.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
#[repr(u8)]
pub enum ExecError {
    /// A length exceeds its slice, a cursor leaves its frame, or the cells,
    /// frames, or call stack are full.
    OutOfBounds = 1,
    /// A node or type index is out of range, an `op` is unknown, or a type
    /// does not have the shape its combinator needs.
    InvalidNode = 2,
    /// A frame stack is empty or misordered: moving a write frame that is not
    /// full, dropping the input frame, or dropping frames out of LIFO order.
    FrameOrder = 3,
    /// The pruned branch of `assertl` or `assertr` was reached.
    AssertFailed = 4,
    /// A `fail` node was reached.
    FailNode = 5,
    /// A jet was reached; jets are not executed yet.
    UnsupportedJet = 6,
    /// `max_steps` call steps ran before the program finished.
    StepLimitExceeded = 7,
}

/// Bit Machine registers.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
#[repr(C)]
struct Regs {
    /// One past the last allocated cell.
    cell_top: u32,
    /// Live read frames.
    read_len: u32,
    /// Live write frames.
    write_len: u32,
    /// Live call steps.
    stack_len: u32,
}

/// The larger of `a` and `b`.
fn max(a: u32, b: u32) -> u32 {
    if a > b { a } else { b }
}

/// `x + 1`, or `OutOfBounds`.
fn inc(x: u32) -> Result<u32, ExecError> {
    match x.checked_add(1) {
        Some(y) => Ok(y),
        None => Err(ExecError::OutOfBounds),
    }
}

/// Whether the cells `[0, end)` fit in `len` bytes.
fn bits_fit(len: usize, end: u32) -> bool {
    if end == 0 {
        return true;
    }
    (((end - 1) / 8) as usize) < len
}

/// Cell `pos` of `cells`, as `0` or `1`.
pub fn get_bit(cells: &[u8], pos: u32) -> Result<u8, ExecError> {
    let byte = (pos / 8) as usize;
    if byte >= cells.len() {
        return Err(ExecError::OutOfBounds);
    }
    Ok((cells[byte] >> (7 - pos % 8)) & 1)
}

/// Sets cell `pos` of `cells` to the low bit of `bit`.
pub fn set_bit(cells: &mut [u8], pos: u32, bit: u8) -> Result<(), ExecError> {
    let byte = (pos / 8) as usize;
    if byte >= cells.len() {
        return Err(ExecError::OutOfBounds);
    }
    let shift = 7 - pos % 8;
    let mask = 1u8 << shift;
    cells[byte] = (cells[byte] & !mask) | ((bit & 1) << shift);
    Ok(())
}

/// Copies cells `[src, src + len)` of `cells` to `[dst, dst + len)`, one cell
/// at a time in increasing order. On error nothing is written.
pub fn copy_bits(cells: &mut [u8], src: u32, dst: u32, len: u32) -> Result<(), ExecError> {
    let src_end = match src.checked_add(len) {
        Some(e) => e,
        None => return Err(ExecError::OutOfBounds),
    };
    let dst_end = match dst.checked_add(len) {
        Some(e) => e,
        None => return Err(ExecError::OutOfBounds),
    };
    if !bits_fit(cells.len(), src_end) || !bits_fit(cells.len(), dst_end) {
        return Err(ExecError::OutOfBounds);
    }
    // `s - src == d - dst` throughout, so both bounds are reached together.
    let mut res = Ok(());
    let mut s = src;
    let mut d = dst;
    while s < src_end && d < dst_end {
        match get_bit(cells, s) {
            Ok(bit) => {
                if let Err(e) = set_bit(cells, d, bit) {
                    res = Err(e);
                    break;
                }
            }
            Err(e) => {
                res = Err(e);
                break;
            }
        }
        s += 1;
        d += 1;
    }
    res
}

/// Copies cells `[src_bit, src_bit + len)` of `src_buf` to
/// `[dst_bit, dst_bit + len)` of `dst_cells`. On error nothing is written.
pub fn copy_from_buf(
    dst_cells: &mut [u8],
    dst_bit: u32,
    src_buf: &[u8],
    src_bit: u32,
    len: u32,
) -> Result<(), ExecError> {
    let src_end = match src_bit.checked_add(len) {
        Some(e) => e,
        None => return Err(ExecError::OutOfBounds),
    };
    let dst_end = match dst_bit.checked_add(len) {
        Some(e) => e,
        None => return Err(ExecError::OutOfBounds),
    };
    if !bits_fit(src_buf.len(), src_end) || !bits_fit(dst_cells.len(), dst_end) {
        return Err(ExecError::OutOfBounds);
    }
    // `s - src_bit == d - dst_bit` throughout, so both bounds are reached
    // together.
    let mut res = Ok(());
    let mut s = src_bit;
    let mut d = dst_bit;
    while s < src_end && d < dst_end {
        match get_bit(src_buf, s) {
            Ok(bit) => {
                if let Err(e) = set_bit(dst_cells, d, bit) {
                    res = Err(e);
                    break;
                }
            }
            Err(e) => {
                res = Err(e);
                break;
            }
        }
        s += 1;
        d += 1;
    }
    res
}

/// Writes the `8 * bytes.len()` bits of `bytes`, MSB-first, to the cells
/// starting at `dst`. On error nothing is written.
pub fn write_bytes_bits(cells: &mut [u8], dst: u32, bytes: &[u8]) -> Result<(), ExecError> {
    if bytes.len() > (u32::MAX / 8) as usize {
        return Err(ExecError::OutOfBounds);
    }
    copy_from_buf(cells, dst, bytes, 0, (bytes.len() as u32) * 8)
}

/// The active frame of the stack `frames[..len]`.
fn top(frames: &[Frame], len: u32) -> Result<Frame, ExecError> {
    if len == 0 {
        return Err(ExecError::FrameOrder);
    }
    let i = (len - 1) as usize;
    if i >= frames.len() {
        return Err(ExecError::OutOfBounds);
    }
    Ok(frames[i])
}

/// Replaces the active frame of the stack `frames[..len]` by `f`.
fn set_top(frames: &mut [Frame], len: u32, f: Frame) -> Result<(), ExecError> {
    if len == 0 {
        return Err(ExecError::FrameOrder);
    }
    let i = (len - 1) as usize;
    if i >= frames.len() {
        return Err(ExecError::OutOfBounds);
    }
    frames[i] = f;
    Ok(())
}

/// `f.cursor + n`, if that does not pass `f.end`.
fn advance(f: Frame, n: u32) -> Result<u32, ExecError> {
    match f.cursor.checked_add(n) {
        Some(c) => {
            if c > f.end {
                Err(ExecError::OutOfBounds)
            } else {
                Ok(c)
            }
        }
        None => Err(ExecError::OutOfBounds),
    }
}

/// Frame `f` with its cursor at `cursor`.
fn with_cursor(f: Frame, cursor: u32) -> Frame {
    Frame {
        start: f.start,
        cursor,
        end: f.end,
        _pad: 0,
    }
}

/// Writes `bit` at the write cursor and advances it.
fn write_bit(
    cells: &mut [u8],
    write_frames: &mut [Frame],
    regs: &Regs,
    bit: u8,
) -> Result<(), ExecError> {
    let w = match top(write_frames, regs.write_len) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    let c = match advance(w, 1) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    if let Err(e) = set_bit(cells, w.cursor, bit) {
        return Err(e);
    }
    set_top(write_frames, regs.write_len, with_cursor(w, c))
}

/// Advances the write cursor by `n` without writing.
fn skip(write_frames: &mut [Frame], regs: &Regs, n: u32) -> Result<(), ExecError> {
    let w = match top(write_frames, regs.write_len) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    match advance(w, n) {
        Ok(c) => set_top(write_frames, regs.write_len, with_cursor(w, c)),
        Err(e) => Err(e),
    }
}

/// Copies `n` cells from the read cursor to the write cursor and advances the
/// write cursor.
fn copy(
    cells: &mut [u8],
    read_frames: &[Frame],
    write_frames: &mut [Frame],
    regs: &Regs,
    n: u32,
) -> Result<(), ExecError> {
    let r = match top(read_frames, regs.read_len) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    let w = match top(write_frames, regs.write_len) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    if let Err(e) = advance(r, n) {
        return Err(e);
    }
    let c = match advance(w, n) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    if let Err(e) = copy_bits(cells, r.cursor, w.cursor, n) {
        return Err(e);
    }
    set_top(write_frames, regs.write_len, with_cursor(w, c))
}

/// Copies `n` cells of `buf` from cell `off` to the write cursor and advances
/// the write cursor.
fn write_buf(
    cells: &mut [u8],
    write_frames: &mut [Frame],
    regs: &Regs,
    buf: &[u8],
    off: u32,
    n: u32,
) -> Result<(), ExecError> {
    let w = match top(write_frames, regs.write_len) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    let c = match advance(w, n) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    if let Err(e) = copy_from_buf(cells, w.cursor, buf, off, n) {
        return Err(e);
    }
    set_top(write_frames, regs.write_len, with_cursor(w, c))
}

/// Advances the read cursor by `n`.
fn fwd(read_frames: &mut [Frame], regs: &Regs, n: u32) -> Result<(), ExecError> {
    let r = match top(read_frames, regs.read_len) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    match advance(r, n) {
        Ok(c) => set_top(read_frames, regs.read_len, with_cursor(r, c)),
        Err(e) => Err(e),
    }
}

/// Moves the read cursor back by `n`.
fn back(read_frames: &mut [Frame], regs: &Regs, n: u32) -> Result<(), ExecError> {
    let r = match top(read_frames, regs.read_len) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    match r.cursor.checked_sub(n) {
        Some(c) => {
            if c < r.start {
                Err(ExecError::OutOfBounds)
            } else {
                set_top(read_frames, regs.read_len, with_cursor(r, c))
            }
        }
        None => Err(ExecError::OutOfBounds),
    }
}

/// Pushes an empty write frame of `n` cells at `cell_top`.
fn new_frame(
    cells_len: usize,
    read_cap: usize,
    write_frames: &mut [Frame],
    regs: &mut Regs,
    n: u32,
) -> Result<(), ExecError> {
    let cap = if read_cap < write_frames.len() {
        read_cap
    } else {
        write_frames.len()
    };
    let w = regs.write_len as usize;
    if w >= cap || regs.read_len as usize >= cap - w {
        return Err(ExecError::OutOfBounds);
    }
    let end = match regs.cell_top.checked_add(n) {
        Some(e) => e,
        None => return Err(ExecError::OutOfBounds),
    };
    if !bits_fit(cells_len, end) {
        return Err(ExecError::OutOfBounds);
    }
    let write_len = match inc(regs.write_len) {
        Ok(l) => l,
        Err(e) => return Err(e),
    };
    if w >= write_frames.len() {
        return Err(ExecError::OutOfBounds);
    }
    write_frames[w] = Frame {
        start: regs.cell_top,
        cursor: regs.cell_top,
        end,
        _pad: 0,
    };
    regs.write_len = write_len;
    regs.cell_top = end;
    Ok(())
}

/// Moves the active write frame, which must be full, to the read stack with
/// its cursor at its start.
fn move_frame(
    read_frames: &mut [Frame],
    write_frames: &[Frame],
    regs: &mut Regs,
) -> Result<(), ExecError> {
    if regs.write_len < 2 {
        return Err(ExecError::FrameOrder);
    }
    let w = match top(write_frames, regs.write_len) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    if w.cursor != w.end {
        return Err(ExecError::FrameOrder);
    }
    let read_len = match inc(regs.read_len) {
        Ok(l) => l,
        Err(e) => return Err(e),
    };
    let r = regs.read_len as usize;
    if r >= read_frames.len() {
        return Err(ExecError::OutOfBounds);
    }
    read_frames[r] = with_cursor(w, w.start);
    regs.read_len = read_len;
    regs.write_len -= 1;
    Ok(())
}

/// Drops the active read frame, which must not be the input frame and must
/// end at `cell_top`, and frees its cells.
fn drop_frame(read_frames: &[Frame], regs: &mut Regs) -> Result<(), ExecError> {
    if regs.read_len < 2 {
        return Err(ExecError::FrameOrder);
    }
    let r = match top(read_frames, regs.read_len) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    if r.end != regs.cell_top || r.start > r.end {
        return Err(ExecError::FrameOrder);
    }
    regs.cell_top = r.start;
    regs.read_len -= 1;
    Ok(())
}

/// Pushes the call step `(tag, arg)`.
fn push(call_stack: &mut [CallStep], regs: &mut Regs, tag: u32, arg: u32) -> Result<(), ExecError> {
    let stack_len = match inc(regs.stack_len) {
        Ok(l) => l,
        Err(e) => return Err(e),
    };
    let i = regs.stack_len as usize;
    if i >= call_stack.len() {
        return Err(ExecError::OutOfBounds);
    }
    call_stack[i] = CallStep { tag, arg };
    regs.stack_len = stack_len;
    Ok(())
}

/// `nodes[idx]`: `InvalidNode` if `idx >= node_len`.
fn node_at(nodes: &[Node], node_len: usize, idx: u32) -> Result<Node, ExecError> {
    let i = idx as usize;
    if i >= node_len {
        return Err(ExecError::InvalidNode);
    }
    if i >= nodes.len() {
        return Err(ExecError::OutOfBounds);
    }
    Ok(nodes[i])
}

/// `tys[idx]`: `InvalidNode` if `idx >= ty_len`.
fn ty_at(tys: &[TyEntry], ty_len: usize, idx: u32) -> Result<TyEntry, ExecError> {
    let i = idx as usize;
    if i >= ty_len {
        return Err(ExecError::InvalidNode);
    }
    if i >= tys.len() {
        return Err(ExecError::OutOfBounds);
    }
    Ok(tys[i])
}

/// Bit width of `tys[idx]`.
fn ty_width(tys: &[TyEntry], ty_len: usize, idx: u32) -> Result<u32, ExecError> {
    match ty_at(tys, ty_len, idx) {
        Ok(e) => Ok(e.bit_width),
        Err(e) => Err(e),
    }
}

/// Children `(left, right)` of `tys[idx]`, which must have tag `tag`.
fn ty_split(tys: &[TyEntry], ty_len: usize, idx: u32, tag: u32) -> Result<(u32, u32), ExecError> {
    match ty_at(tys, ty_len, idx) {
        Ok(e) => {
            if e.tag == tag {
                Ok((e.left, e.right))
            } else {
                Err(ExecError::InvalidNode)
            }
        }
        Err(e) => Err(e),
    }
}

/// Paddings `(padL A B, padR A B)` of the sum `tys[idx] = A + B`.
fn sum_pads(tys: &[TyEntry], ty_len: usize, idx: u32) -> Result<(u32, u32), ExecError> {
    let (a, b) = match ty_split(tys, ty_len, idx, TY_SUM) {
        Ok(ab) => ab,
        Err(e) => return Err(e),
    };
    let aw = match ty_width(tys, ty_len, a) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let bw = match ty_width(tys, ty_len, b) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let m = max(aw, bw);
    Ok((m - aw, m - bw))
}

/// `injl t` (`bit = 0`) or `injr t` (`bit = 1`): writes the tag and padding
/// of the target sum, then runs `t`.
fn exec_inj(
    tys: &[TyEntry],
    ty_len: usize,
    node: Node,
    cells: &mut [u8],
    write_frames: &mut [Frame],
    call_stack: &mut [CallStep],
    regs: &mut Regs,
    bit: u8,
) -> Result<(), ExecError> {
    let (pad_l, pad_r) = match sum_pads(tys, ty_len, node.tgt_ty) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    if let Err(e) = write_bit(cells, write_frames, regs, bit) {
        return Err(e);
    }
    let pad = if bit == 0 { pad_l } else { pad_r };
    if let Err(e) = skip(write_frames, regs, pad) {
        return Err(e);
    }
    push(call_stack, regs, STEP_GOTO, node.left)
}

/// `drop t : A × B ⊢ C`: runs `t` on `B` by skipping `A` in the read frame.
fn exec_drop(
    tys: &[TyEntry],
    ty_len: usize,
    node: Node,
    read_frames: &mut [Frame],
    call_stack: &mut [CallStep],
    regs: &mut Regs,
) -> Result<(), ExecError> {
    let (a, _) = match ty_split(tys, ty_len, node.src_ty, TY_PROD) {
        Ok(ab) => ab,
        Err(e) => return Err(e),
    };
    let aw = match ty_width(tys, ty_len, a) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    if let Err(e) = fwd(read_frames, regs, aw) {
        return Err(e);
    }
    if let Err(e) = push(call_stack, regs, STEP_BACK, aw) {
        return Err(e);
    }
    push(call_stack, regs, STEP_GOTO, node.left)
}

/// `comp s t : A ⊢ C` with `s : A ⊢ B`: runs `s` into a new frame for `B`,
/// then `t` reading it.
fn exec_comp(
    tys: &[TyEntry],
    ty_len: usize,
    nodes: &[Node],
    node_len: usize,
    node: Node,
    cells_len: usize,
    read_cap: usize,
    write_frames: &mut [Frame],
    call_stack: &mut [CallStep],
    regs: &mut Regs,
) -> Result<(), ExecError> {
    let s = match node_at(nodes, node_len, node.left) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let mid = match ty_width(tys, ty_len, s.tgt_ty) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    if let Err(e) = new_frame(cells_len, read_cap, write_frames, regs, mid) {
        return Err(e);
    }
    if let Err(e) = push(call_stack, regs, STEP_DROP_FRAME, 0) {
        return Err(e);
    }
    if let Err(e) = push(call_stack, regs, STEP_GOTO, node.right) {
        return Err(e);
    }
    if let Err(e) = push(call_stack, regs, STEP_MOVE_FRAME, 0) {
        return Err(e);
    }
    push(call_stack, regs, STEP_GOTO, node.left)
}

/// `case s t`, `assertl s _`, or `assertr _ t` on `(A + B) × C`: peeks the
/// tag, skips it and its padding, and runs the selected branch.
fn exec_case(
    tys: &[TyEntry],
    ty_len: usize,
    node: Node,
    cells: &[u8],
    read_frames: &mut [Frame],
    call_stack: &mut [CallStep],
    regs: &mut Regs,
) -> Result<(), ExecError> {
    let (ab, _) = match ty_split(tys, ty_len, node.src_ty, TY_PROD) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (pad_l, pad_r) = match sum_pads(tys, ty_len, ab) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let r = match top(read_frames, regs.read_len) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    if r.cursor >= r.end {
        return Err(ExecError::OutOfBounds);
    }
    let bit = match get_bit(cells, r.cursor) {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    let (pad, next) = if bit == 0 {
        if node.op == OP_ASSERTR {
            return Err(ExecError::AssertFailed);
        }
        (pad_l, node.left)
    } else {
        if node.op == OP_ASSERTL {
            return Err(ExecError::AssertFailed);
        }
        (pad_r, node.right)
    };
    let n = match pad.checked_add(1) {
        Some(n) => n,
        None => return Err(ExecError::OutOfBounds),
    };
    if let Err(e) = fwd(read_frames, regs, n) {
        return Err(e);
    }
    if let Err(e) = push(call_stack, regs, STEP_BACK, n) {
        return Err(e);
    }
    push(call_stack, regs, STEP_GOTO, next)
}

/// `disconnect s t : A ⊢ B × D` with `s : 2^256 × A ⊢ B × C` and `t : C ⊢ D`:
/// runs `s` on `(cmr(t), a)`, copies its `B` to the output, and runs `t` on
/// its `C`.
fn exec_disconnect(
    tys: &[TyEntry],
    ty_len: usize,
    nodes: &[Node],
    roots: &[NodeRoots],
    node_len: usize,
    node: Node,
    cells: &mut [u8],
    read_frames: &mut [Frame],
    write_frames: &mut [Frame],
    call_stack: &mut [CallStep],
    regs: &mut Regs,
) -> Result<(), ExecError> {
    let s = match node_at(nodes, node_len, node.left) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let t = node.right as usize;
    if t >= node_len {
        return Err(ExecError::InvalidNode);
    }
    if t >= roots.len() {
        return Err(ExecError::OutOfBounds);
    }
    let cmr = roots[t].cmr;
    let src_w = match ty_width(tys, ty_len, s.src_ty) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let a_w = match ty_width(tys, ty_len, node.src_ty) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let (b, _) = match ty_split(tys, ty_len, s.tgt_ty, TY_PROD) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let tgt_w = match ty_width(tys, ty_len, s.tgt_ty) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let b_w = match ty_width(tys, ty_len, b) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    match a_w.checked_add(256) {
        Some(w) => {
            if w != src_w {
                return Err(ExecError::InvalidNode);
            }
        }
        None => return Err(ExecError::InvalidNode),
    }
    let read_cap = read_frames.len();
    if let Err(e) = new_frame(cells.len(), read_cap, write_frames, regs, src_w) {
        return Err(e);
    }
    if let Err(e) = write_buf(cells, write_frames, regs, &cmr, 0, 256) {
        return Err(e);
    }
    if let Err(e) = copy(cells, read_frames, write_frames, regs, a_w) {
        return Err(e);
    }
    if let Err(e) = move_frame(read_frames, write_frames, regs) {
        return Err(e);
    }
    if let Err(e) = new_frame(cells.len(), read_cap, write_frames, regs, tgt_w) {
        return Err(e);
    }
    if let Err(e) = push(call_stack, regs, STEP_DROP_FRAME, 0) {
        return Err(e);
    }
    if let Err(e) = push(call_stack, regs, STEP_DROP_FRAME, 0) {
        return Err(e);
    }
    if let Err(e) = push(call_stack, regs, STEP_GOTO, node.right) {
        return Err(e);
    }
    if let Err(e) = push(call_stack, regs, STEP_COPY_FWD, b_w) {
        return Err(e);
    }
    if let Err(e) = push(call_stack, regs, STEP_MOVE_FRAME, 0) {
        return Err(e);
    }
    push(call_stack, regs, STEP_GOTO, node.left)
}

/// Runs node `idx`: performs its own Bit Machine instructions and pushes the
/// call steps of its children.
fn exec_node(
    tys: &[TyEntry],
    ty_len: usize,
    nodes: &[Node],
    roots: &[NodeRoots],
    node_len: usize,
    witness_bits: &[u8],
    word_bits: &[u8],
    cells: &mut [u8],
    read_frames: &mut [Frame],
    write_frames: &mut [Frame],
    call_stack: &mut [CallStep],
    regs: &mut Regs,
    idx: u32,
) -> Result<(), ExecError> {
    let node = match node_at(nodes, node_len, idx) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let op = node.op;
    if op == OP_UNIT {
        Ok(())
    } else if op == OP_IDEN {
        match ty_width(tys, ty_len, node.src_ty) {
            Ok(w) => copy(cells, read_frames, write_frames, regs, w),
            Err(e) => Err(e),
        }
    } else if op == OP_INJL {
        exec_inj(tys, ty_len, node, cells, write_frames, call_stack, regs, 0)
    } else if op == OP_INJR {
        exec_inj(tys, ty_len, node, cells, write_frames, call_stack, regs, 1)
    } else if op == OP_TAKE {
        push(call_stack, regs, STEP_GOTO, node.left)
    } else if op == OP_DROP {
        exec_drop(tys, ty_len, node, read_frames, call_stack, regs)
    } else if op == OP_COMP {
        exec_comp(
            tys,
            ty_len,
            nodes,
            node_len,
            node,
            cells.len(),
            read_frames.len(),
            write_frames,
            call_stack,
            regs,
        )
    } else if op == OP_CASE || op == OP_ASSERTL || op == OP_ASSERTR {
        exec_case(tys, ty_len, node, cells, read_frames, call_stack, regs)
    } else if op == OP_PAIR {
        if let Err(e) = push(call_stack, regs, STEP_GOTO, node.right) {
            return Err(e);
        }
        push(call_stack, regs, STEP_GOTO, node.left)
    } else if op == OP_DISCONNECT {
        exec_disconnect(
            tys,
            ty_len,
            nodes,
            roots,
            node_len,
            node,
            cells,
            read_frames,
            write_frames,
            call_stack,
            regs,
        )
    } else if op == OP_WITNESS || op == OP_WORD {
        let w = match ty_width(tys, ty_len, node.tgt_ty) {
            Ok(w) => w,
            Err(e) => return Err(e),
        };
        if op == OP_WITNESS {
            if node.right != w {
                return Err(ExecError::InvalidNode);
            }
            write_buf(cells, write_frames, regs, witness_bits, node.left, w)
        } else {
            write_buf(cells, write_frames, regs, word_bits, node.left, w)
        }
    } else if op == OP_FAIL {
        Err(ExecError::FailNode)
    } else if op == OP_JET {
        Err(ExecError::UnsupportedJet)
    } else {
        Err(ExecError::InvalidNode)
    }
}

/// Runs one popped call step.
fn exec_step(
    tys: &[TyEntry],
    ty_len: usize,
    nodes: &[Node],
    roots: &[NodeRoots],
    node_len: usize,
    witness_bits: &[u8],
    word_bits: &[u8],
    cells: &mut [u8],
    read_frames: &mut [Frame],
    write_frames: &mut [Frame],
    call_stack: &mut [CallStep],
    regs: &mut Regs,
    step: CallStep,
) -> Result<(), ExecError> {
    if step.tag == STEP_GOTO {
        exec_node(
            tys,
            ty_len,
            nodes,
            roots,
            node_len,
            witness_bits,
            word_bits,
            cells,
            read_frames,
            write_frames,
            call_stack,
            regs,
            step.arg,
        )
    } else if step.tag == STEP_MOVE_FRAME {
        move_frame(read_frames, write_frames, regs)
    } else if step.tag == STEP_DROP_FRAME {
        drop_frame(read_frames, regs)
    } else if step.tag == STEP_COPY_FWD {
        if let Err(e) = copy(cells, read_frames, write_frames, regs, step.arg) {
            return Err(e);
        }
        fwd(read_frames, regs, step.arg)
    } else if step.tag == STEP_BACK {
        back(read_frames, regs, step.arg)
    } else {
        Err(ExecError::InvalidNode)
    }
}

/// Runs node `root_idx : A ⊢ B` of the arena `nodes[..node_len]` (with roots
/// `roots[..node_len]` and types `tys[..ty_len]`) on the input already stored
/// in cells `[0, |A|)`, and returns the output frame `[|A|, |A| + |B|)`.
///
/// `witness` nodes read their `right` bits from `witness_bits` at bit offset
/// `left`; `word` nodes read theirs from `word_bits` at bit offset `left`.
/// At most `max_steps` call steps are popped. Buffer requirements are in the
/// [module documentation](self); `cells` must hold at least `|A| + |B|` bits
/// and `read_frames`, `write_frames`, and `call_stack` at least
/// `IO_EXTRA_FRAMES`, `IO_EXTRA_FRAMES`, and `1` entries. On error the buffers
/// hold partial state.
pub fn exec_into(
    tys: &[TyEntry],
    ty_len: usize,
    nodes: &[Node],
    roots: &[NodeRoots],
    node_len: usize,
    root_idx: u32,
    witness_bits: &[u8],
    word_bits: &[u8],
    cells: &mut [u8],
    read_frames: &mut [Frame],
    write_frames: &mut [Frame],
    call_stack: &mut [CallStep],
    max_steps: u32,
) -> Result<Frame, ExecError> {
    if ty_len > tys.len() || node_len > nodes.len() || node_len > roots.len() {
        return Err(ExecError::OutOfBounds);
    }
    if root_idx as usize >= node_len {
        return Err(ExecError::OutOfBounds);
    }
    let root = match node_at(nodes, node_len, root_idx) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let src_w = match ty_width(tys, ty_len, root.src_ty) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let tgt_w = match ty_width(tys, ty_len, root.tgt_ty) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let io = match src_w.checked_add(tgt_w) {
        Some(w) => w,
        None => return Err(ExecError::OutOfBounds),
    };
    if !bits_fit(cells.len(), io) {
        return Err(ExecError::OutOfBounds);
    }
    if read_frames.len() < 2 || write_frames.len() < 2 || call_stack.is_empty() {
        return Err(ExecError::OutOfBounds);
    }
    read_frames[0] = Frame {
        start: 0,
        cursor: 0,
        end: src_w,
        _pad: 0,
    };
    write_frames[0] = Frame {
        start: src_w,
        cursor: src_w,
        end: io,
        _pad: 0,
    };
    call_stack[0] = CallStep {
        tag: STEP_GOTO,
        arg: root_idx,
    };
    let mut regs = Regs {
        cell_top: io,
        read_len: 1,
        write_len: 1,
        stack_len: 1,
    };
    let mut res = Ok(());
    let mut remaining = max_steps;
    while regs.stack_len > 0 {
        if remaining == 0 {
            res = Err(ExecError::StepLimitExceeded);
            break;
        }
        remaining -= 1;
        regs.stack_len -= 1;
        let i = regs.stack_len as usize;
        if i >= call_stack.len() {
            res = Err(ExecError::OutOfBounds);
            break;
        }
        let step = call_stack[i];
        if let Err(e) = exec_step(
            tys,
            ty_len,
            nodes,
            roots,
            node_len,
            witness_bits,
            word_bits,
            cells,
            read_frames,
            write_frames,
            call_stack,
            &mut regs,
            step,
        ) {
            res = Err(e);
            break;
        }
    }
    if let Err(e) = res {
        return Err(e);
    }
    if regs.read_len != 1 || regs.write_len != 1 {
        return Err(ExecError::FrameOrder);
    }
    match top(write_frames, regs.write_len) {
        Ok(out) => {
            if out.cursor != out.end {
                return Err(ExecError::FrameOrder);
            }
            Ok(out)
        }
        Err(e) => Err(e),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::{NodeBounds, compute_bounds_into, node_bounds_step};
    use crate::test_arena::{Arena, Sizes, bits, bits_of, cells_of};
    use crate::types::TY_UNIT;

    const OOB: Result<Vec<u8>, ExecError> = Err(ExecError::OutOfBounds);

    /// Popped call steps of a run of `root`, for programs without `case`,
    /// `assertl`, or `assertr`.
    fn steps(a: &Arena, root: u32) -> u32 {
        let n = a.node(root);
        match n.op {
            OP_INJL | OP_INJR | OP_TAKE => 1 + steps(a, n.left),
            OP_DROP => 2 + steps(a, n.left),
            OP_PAIR => 1 + steps(a, n.left) + steps(a, n.right),
            OP_COMP => 3 + steps(a, n.left) + steps(a, n.right),
            OP_DISCONNECT => 5 + steps(a, n.left) + steps(a, n.right),
            OP_CASE | OP_ASSERTL | OP_ASSERTR => panic!("branch depends on the input"),
            _ => 1,
        }
    }

    /// Runs `root` with buffers sized exactly from its bounds and exactly
    /// `steps` steps, then once with each buffer one slot short and once with
    /// one step less, and returns the output.
    fn assert_tight(
        a: &Arena,
        root: u32,
        input: &[u8],
        witness: &[u8],
        words: &[u8],
        steps: u32,
    ) -> Vec<u8> {
        check_tight(a, root, input, witness, words, steps, true)
    }

    /// [`assert_tight`] except for cells, for programs with `witness` nodes:
    /// `exec_into` writes a witness value straight into the active write
    /// frame, while `extra_cells` (as upstream) also counts `|B|` for it.
    fn assert_tight_but_cells(
        a: &Arena,
        root: u32,
        input: &[u8],
        witness: &[u8],
        words: &[u8],
        steps: u32,
    ) -> Vec<u8> {
        check_tight(a, root, input, witness, words, steps, false)
    }

    fn check_tight(
        a: &Arena,
        root: u32,
        input: &[u8],
        witness: &[u8],
        words: &[u8],
        steps: u32,
        cells_tight: bool,
    ) -> Vec<u8> {
        let z = Sizes {
            steps,
            ..a.exact(root)
        };
        let run = |z: Sizes| a.run_sized(root, input, witness, words, z);
        let out = run(z).expect("exact bounds suffice");
        if cells_tight && z.cell_bytes > 0 {
            let cell_bytes = z.cell_bytes - 1;
            assert_eq!(run(Sizes { cell_bytes, ..z }), OOB, "cells");
        }
        let read_frames = z.read_frames - 1;
        assert_eq!(run(Sizes { read_frames, ..z }), OOB, "read frames");
        let write_frames = z.write_frames - 1;
        assert_eq!(run(Sizes { write_frames, ..z }), OOB, "write frames");
        let stack = z.stack - 1;
        assert_eq!(run(Sizes { stack, ..z }), OOB, "call stack");
        let steps = z.steps - 1;
        assert_eq!(
            run(Sizes { steps, ..z }),
            Err(ExecError::StepLimitExceeded),
            "steps"
        );
        out
    }

    fn concat(parts: &[&[u8]]) -> Vec<u8> {
        parts.concat()
    }

    #[test]
    fn layout() {
        assert_eq!(core::mem::size_of::<Frame>(), 16);
        assert_eq!(core::mem::align_of::<Frame>(), 4);
        assert_eq!(core::mem::size_of::<CallStep>(), 8);
        assert_eq!(core::mem::align_of::<CallStep>(), 4);
        assert_eq!(core::mem::size_of::<ExecError>(), 1);
        assert_eq!(core::mem::size_of::<Regs>(), 16);
    }

    #[test]
    fn get_and_set_bit() {
        let mut c = [0b1010_0000u8, 0x0f];
        let got: Vec<u8> = (0..16).map(|p| get_bit(&c, p).unwrap()).collect();
        assert_eq!(got, bits(&c), "MSB-first");
        assert_eq!(get_bit(&c, 16), Err(ExecError::OutOfBounds));
        assert_eq!(get_bit(&c, u32::MAX), Err(ExecError::OutOfBounds));
        assert_eq!(get_bit(&[], 0), Err(ExecError::OutOfBounds));

        assert_eq!(set_bit(&mut c, 1, 1), Ok(()));
        assert_eq!(c, [0b1110_0000, 0x0f]);
        assert_eq!(set_bit(&mut c, 0, 2), Ok(()), "only the low bit counts");
        assert_eq!(c, [0b0110_0000, 0x0f]);
        assert_eq!(set_bit(&mut c, 15, 0xfe), Ok(()));
        assert_eq!(set_bit(&mut c, 8, 0xff), Ok(()));
        assert_eq!(c, [0b0110_0000, 0x8e]);
        assert_eq!(set_bit(&mut c, 16, 1), Err(ExecError::OutOfBounds));
        assert_eq!(set_bit(&mut [], 0, 1), Err(ExecError::OutOfBounds));
        assert_eq!(c, [0b0110_0000, 0x8e]);
    }

    #[test]
    fn copy_primitives() {
        // `copy_bits`: unaligned, across byte boundaries.
        let mut c = [0xa5, 0x00, 0x00];
        assert_eq!(copy_bits(&mut c, 0, 11, 8), Ok(()));
        assert_eq!(c, [0xa5, 0x14, 0xa0]);
        assert_eq!(cells_of(&c, 11, 19), bits(&[0xa5]));
        // Empty copies at the end of the buffer; out-of-range and overflowing
        // copies write nothing.
        assert_eq!(copy_bits(&mut c, 24, 24, 0), Ok(()));
        assert_eq!(copy_bits(&mut c, 25, 0, 0), Err(ExecError::OutOfBounds));
        assert_eq!(copy_bits(&mut c, 17, 0, 8), Err(ExecError::OutOfBounds));
        assert_eq!(copy_bits(&mut c, 0, 17, 8), Err(ExecError::OutOfBounds));
        assert_eq!(
            copy_bits(&mut c, u32::MAX, 0, 1),
            Err(ExecError::OutOfBounds)
        );
        assert_eq!(
            copy_bits(&mut c, 0, 1, u32::MAX),
            Err(ExecError::OutOfBounds)
        );
        assert_eq!(c, [0xa5, 0x14, 0xa0]);
        // Overlapping copies run one cell at a time in increasing order.
        let mut c = [0b1000_0000, 0x00];
        assert_eq!(copy_bits(&mut c, 0, 1, 8), Ok(()));
        assert_eq!(c, [0xff, 0x80]);

        // `copy_from_buf`.
        let buf = [0xde, 0xad, 0xbe, 0xef];
        let mut d = [0u8; 5];
        assert_eq!(copy_from_buf(&mut d, 3, &buf, 4, 24), Ok(()));
        assert_eq!(cells_of(&d, 3, 27), bits(&buf)[4..28]);
        assert_eq!(cells_of(&d, 0, 3), [0, 0, 0]);
        assert_eq!(cells_of(&d, 27, 40), [0; 13]);
        let before = d;
        assert_eq!(
            copy_from_buf(&mut d, 0, &buf, 9, 24),
            Err(ExecError::OutOfBounds)
        );
        assert_eq!(
            copy_from_buf(&mut d, 17, &buf, 0, 24),
            Err(ExecError::OutOfBounds)
        );
        assert_eq!(
            copy_from_buf(&mut d, u32::MAX, &buf, 0, 1),
            Err(ExecError::OutOfBounds)
        );
        assert_eq!(
            copy_from_buf(&mut d, 0, &buf, 1, u32::MAX),
            Err(ExecError::OutOfBounds)
        );
        assert_eq!(copy_from_buf(&mut d, 40, &buf, 32, 0), Ok(()));
        assert_eq!(d, before);

        // `write_bytes_bits`.
        let mut d = [0u8; 3];
        assert_eq!(write_bytes_bits(&mut d, 5, &[0x12, 0x34]), Ok(()));
        assert_eq!(cells_of(&d, 5, 21), bits(&[0x12, 0x34]));
        assert_eq!(cells_of(&d, 0, 5), [0; 5]);
        assert_eq!(
            write_bytes_bits(&mut d, 9, &[0x12, 0x34]),
            Err(ExecError::OutOfBounds)
        );
        assert_eq!(write_bytes_bits(&mut d, 24, &[]), Ok(()));
        assert_eq!(cells_of(&d, 5, 21), bits(&[0x12, 0x34]));
    }

    #[test]
    fn iden_unit_take_drop() {
        let mut a = Arena::new();
        let w2 = a.word(2);
        let w3 = a.word(3);
        let p23 = a.prod(w2, w3);
        let iden = a.iden(w3);
        let unit = a.unit(w3);
        let iden2 = a.iden(w2);
        let take = a.take(iden2, p23);
        let drop = a.drop(iden, p23);
        let x = bits_of(0xa5, 8);
        assert_eq!(assert_tight(&a, iden, &x, &[], &[], 1), x);
        assert_eq!(assert_tight(&a, unit, &x, &[], &[], 1), []);
        let bc = bits_of(0xb_a5, 12);
        assert_eq!(assert_tight(&a, take, &bc, &[], &[], 2), bits_of(0xb, 4));
        assert_eq!(assert_tight(&a, drop, &bc, &[], &[], 3), x);
    }

    /// Injections into sums of unequal widths skip their padding without
    /// writing it.
    #[test]
    fn injections_and_padding() {
        let mut a = Arena::new();
        let one = a.one;
        let w2 = a.word(2);
        let w3 = a.word(3);
        let s1w2 = a.sum(one, w2);
        let sw31 = a.sum(w3, one);
        let unit3 = a.unit(w3);
        let injl = a.injl(unit3, s1w2);
        let word = a.const_word(w2, 2, 4);
        let injr = a.injr(word, s1w2);
        let unit1 = a.unit(one);
        let injr_pad = a.injr(unit1, sw31);
        let iden3 = a.iden(w3);
        let injl_full = a.injl(iden3, sw31);
        let x = bits_of(0xa5, 8);

        // `injl unit : 2^8 ⊢ 1 + 2^4`: tag 0 and four padding cells.
        assert_eq!(assert_tight(&a, injl, &x, &[], &[], 2), [0, 0, 0, 0, 0]);
        let z = a.exact(injl);
        let mut cells = vec![0xff; z.cell_bytes];
        assert_eq!(
            a.run_in(&mut cells, injl, &x, &[], &[], z),
            Ok(vec![0, 1, 1, 1, 1]),
            "padding untouched"
        );
        // `injr (word 0b1011) : 1 ⊢ 1 + 2^4`: tag 1, no padding.
        assert_eq!(
            assert_tight(&a, injr, &[], &[], &[0x0b], 2),
            [1, 1, 0, 1, 1]
        );
        // `injr unit : 1 ⊢ 2^8 + 1`: tag 1 and eight padding cells.
        assert_eq!(
            assert_tight(&a, injr_pad, &[], &[], &[], 2),
            concat(&[&[1], &[0; 8]])
        );
        let z = a.exact(injr_pad);
        let mut cells = vec![0xff; z.cell_bytes];
        assert_eq!(
            a.run_in(&mut cells, injr_pad, &[], &[], &[], z),
            Ok(vec![1; 9])
        );
        // `injl iden : 2^8 ⊢ 2^8 + 1`: tag 0, no padding.
        assert_eq!(
            assert_tight(&a, injl_full, &x, &[], &[], 2),
            concat(&[&[0], &x])
        );
    }

    #[test]
    fn comp_pair_witness_word() {
        let mut a = Arena::new();
        let one = a.one;
        let w2 = a.word(2);
        let w3 = a.word(3);
        let w5 = a.word(5);
        let p32 = a.prod(w3, w2);
        let word3 = a.const_word(w3, 3, 0);
        let iden3 = a.iden(w3);
        let comp = a.comp(word3, iden3);
        let unit3 = a.unit(w3);
        let word2 = a.const_word(w2, 2, 8);
        let const2 = a.comp(unit3, word2);
        let pair = a.pair(iden3, const2, p32);
        let wit = a.witness(one, w5, 8, 32);
        let wit_unaligned = a.witness(one, w5, 4, 32);
        let word5 = a.const_word(w5, 5, 3);

        assert_eq!(
            assert_tight(&a, comp, &[], &[], &[0xa5], 5),
            bits_of(0xa5, 8)
        );
        let x = bits_of(0x3c, 8);
        assert_eq!(
            assert_tight(&a, pair, &x, &[], &[0x00, 0x60], 7),
            concat(&[&x, &[0, 1, 1, 0]])
        );

        let deadbeef = bits_of(0xdead_beef, 32);
        let witness = [0xff, 0xde, 0xad, 0xbe, 0xef];
        assert_eq!(
            assert_tight_but_cells(&a, wit, &[], &witness, &[], 1),
            deadbeef
        );
        let shifted = [0x0d, 0xea, 0xdb, 0xee, 0xf0];
        assert_eq!(
            assert_tight_but_cells(&a, wit_unaligned, &[], &shifted, &[], 1),
            deadbeef
        );
        assert_eq!(
            a.run(wit, &[], &witness[..4], &[]),
            OOB,
            "witness too short"
        );
        // The run itself needs only the 32 output cells of the 64 counted.
        let z = Sizes {
            steps: 1,
            ..a.exact(wit)
        };
        assert_eq!(z.cell_bytes, 8);
        let run = |cell_bytes| a.run_sized(wit, &[], &witness, &[], Sizes { cell_bytes, ..z });
        assert_eq!(run(4), Ok(deadbeef.clone()));
        assert_eq!(run(3), OOB);
        let words = [0b0001_1011, 0xd5, 0xb7, 0xdd, 0xe0];
        assert_eq!(assert_tight(&a, word5, &[], &[], &words, 1), deadbeef);
        assert_eq!(a.run(word5, &[], &[], &words[..4]), OOB, "word too short");
    }

    /// `case s t : (1 + 2^4) × 2^8 ⊢ 2^4 × 2^8` and both assertions.
    #[test]
    fn case_and_assertions() {
        let mut a = Arena::new();
        let one = a.one;
        let w2 = a.word(2);
        let w3 = a.word(3);
        let s1w2 = a.sum(one, w2);
        let case_ty = a.prod(s1w2, w3);
        let p13 = a.prod(one, w3);
        let p23 = a.prod(w2, w3);
        let unit = a.unit(p13);
        let word = a.const_word(w2, 2, 0);
        let k = a.comp(unit, word);
        let iden3 = a.iden(w3);
        let c = a.drop(iden3, p13);
        let s = a.pair(k, c, p23);
        let t = a.iden(p23);
        let case = a.case(s, t, case_ty);
        let assertl = a.assertl(s, case_ty);
        let assertr = a.assertr(t, case_ty);
        let f = a.fail(p23, p23);
        let case_fail = a.case(s, f, case_ty);

        let words = [0b0110_0000];
        let cx = bits_of(0xc3, 8);
        let inl = concat(&[&[0], &[1, 0, 1, 0], &cx]);
        let inr = concat(&[&[1], &[1, 0, 0, 1], &cx]);
        let from_s = concat(&[&[0, 1, 1, 0], &cx]);
        let from_t = concat(&[&[1, 0, 0, 1], &cx]);
        // `s` reads `C` after the tag and four padding cells.
        assert_eq!(assert_tight(&a, case, &inl, &[], &words, 11), from_s);
        assert_eq!(a.run(case, &inr, &[], &words), Ok(from_t.clone()));
        assert_eq!(a.run(assertl, &inl, &[], &words), Ok(from_s.clone()));
        assert_eq!(
            a.run(assertl, &inr, &[], &words),
            Err(ExecError::AssertFailed)
        );
        assert_eq!(a.run(assertr, &inr, &[], &words), Ok(from_t));
        assert_eq!(
            a.run(assertr, &inl, &[], &words),
            Err(ExecError::AssertFailed)
        );
        // `fail` in the branch not taken is never reached.
        assert_eq!(a.run(case_fail, &inl, &[], &words), Ok(from_s));
        assert_eq!(
            a.run(case_fail, &inr, &[], &words),
            Err(ExecError::FailNode)
        );
    }

    /// `pair (case s (drop (drop iden))) iden` where `s = drop (case ..)`:
    /// after each `case`, the read cursor is back at the start of its input.
    #[test]
    fn nested_case_restores_cursor() {
        let mut a = Arena::new();
        let one = a.one;
        let w3 = a.word(3);
        let two = a.sum(one, one);
        let x_ty = a.prod(two, w3);
        let top_ty = a.prod(two, x_ty);
        let p13 = a.prod(one, w3);
        let p1x = a.prod(one, x_ty);
        let iden3 = a.iden(w3);
        let si = a.drop(iden3, p13);
        let unit = a.unit(p13);
        let word = a.const_word(w3, 3, 0);
        let ti = a.comp(unit, word);
        let inner = a.case(si, ti, x_ty);
        let so = a.drop(inner, p1x);
        let dx = a.drop(iden3, x_ty);
        let to = a.drop(dx, p1x);
        let outer = a.case(so, to, top_ty);
        let iden_top = a.iden(top_ty);
        let out_ty = a.prod(w3, top_ty);
        let main = a.pair(outer, iden_top, out_ty);

        let c = bits_of(0x5a, 8);
        let k = bits_of(0x3c, 8);
        for (b0, b1, want) in [(0, 0, &c), (0, 1, &k), (1, 0, &c), (1, 1, &c)] {
            let input = concat(&[&[b0, b1], &c]);
            let got = a.run(main, &input, &[], &[0x3c]).unwrap();
            assert_eq!(got, concat(&[want, &input]), "input {b0}{b1}");
        }
    }

    /// `disconnect s t` passes `cmr(t)` to `s` MSB-first and runs `t` on the
    /// `C` half of the output of `s`.
    #[test]
    fn disconnect_passes_cmr() {
        let mut a = Arena::new();
        let w3 = a.word(3);
        let w8 = a.word(8);
        let w33 = a.prod(w3, w3);
        let t_ty = a.prod(w8, w3);
        let s = a.iden(t_ty);
        let iden3 = a.iden(w3);
        let t = a.pair(iden3, iden3, w33);
        let bd = a.prod(w8, w33);
        let d = a.disconnect(s, t, bd);
        let x = bits_of(0xa5, 8);
        let out = assert_tight(&a, d, &x, &[], &[], 9);
        assert_eq!(out, concat(&[&bits(&a.cmr(t)), &x, &x]));
        assert_eq!(out[..256], bits(&a.cmr(t)));

        // `s = pair (drop iden) (take iden) : 2^256 × A ⊢ A × 2^256`: the
        // output is `a` then `t`'s copy of `cmr(t)`.
        let p38 = a.prod(w3, w8);
        let s2_l = a.drop(iden3, t_ty);
        let iden8 = a.iden(w8);
        let s2_r = a.take(iden8, t_ty);
        let s2 = a.pair(s2_l, s2_r, p38);
        let d2 = a.disconnect(s2, iden8, p38);
        assert_eq!(
            assert_tight(&a, d2, &x, &[], &[], 12),
            concat(&[&x, &bits(&a.cmr(iden8))])
        );
    }

    #[test]
    fn fail_and_jet() {
        let mut a = Arena::new();
        let one = a.one;
        let w3 = a.word(3);
        let f = a.fail(one, w3);
        let j = a.jet(one, w3, 0);
        assert_eq!(a.run(f, &[], &[], &[]), Err(ExecError::FailNode));
        assert_eq!(a.run(j, &[], &[], &[]), Err(ExecError::UnsupportedJet));
    }

    /// Each `max_stack` recurrence is reached by a run: deep left and right
    /// children of `pair`, `comp`, and `disconnect`, and a `drop` chain.
    #[test]
    fn max_stack_is_tight() {
        let mut a = Arena::new();
        let one = a.one;
        let w3 = a.word(3);
        let w8 = a.word(8);
        let w2 = a.tys[w3 as usize].left;
        let w1 = a.tys[w2 as usize].left;
        let w0 = a.tys[w1 as usize].left;
        let i0 = a.iden(w0);
        let d1 = a.drop(i0, w1);
        let d2 = a.drop(d1, w2);
        let deep = a.drop(d2, w3);
        let iden3 = a.iden(w3);
        let comp_r = a.comp(iden3, deep);
        let unit3 = a.unit(w3);
        let p01 = a.prod(w0, one);
        let p10 = a.prod(one, w0);
        let pair_l = a.pair(deep, unit3, p01);
        let pair_r = a.pair(unit3, deep, p10);
        let t_ty = a.prod(w8, w3);
        let s = a.iden(t_ty);
        let b0 = a.prod(w8, w0);
        let disc_r = a.disconnect(s, comp_r, b0);

        let b = a.bounds(&[]);
        let ms = |i: u32| b[i as usize].max_stack;
        assert_eq!(
            (ms(deep), ms(comp_r), ms(pair_l), ms(pair_r), ms(disc_r)),
            (4, 5, 5, 4, 7)
        );
        let x = bits_of(0xa5, 8);
        assert_eq!(assert_tight(&a, deep, &x, &[], &[], steps(&a, deep)), [1]);
        assert_eq!(
            assert_tight(&a, comp_r, &x, &[], &[], steps(&a, comp_r)),
            [1]
        );
        assert_eq!(
            assert_tight(&a, pair_l, &x, &[], &[], steps(&a, pair_l)),
            [1]
        );
        assert_eq!(
            assert_tight(&a, pair_r, &x, &[], &[], steps(&a, pair_r)),
            [1]
        );
        let out = assert_tight(&a, disc_r, &x, &[], &[], steps(&a, disc_r));
        assert_eq!(out, concat(&[&bits(&a.cmr(comp_r)), &[1]]));
        assert_eq!(steps(&a, disc_r), 17);
    }

    /// Small helper over raw arenas for hostile inputs.
    struct Raw {
        tys: Vec<TyEntry>,
        nodes: Vec<Node>,
        roots: Vec<NodeRoots>,
    }

    impl Raw {
        fn run(
            &self,
            root: u32,
            cells: usize,
            frames: usize,
            stack: usize,
            steps: u32,
        ) -> Result<Frame, ExecError> {
            let empty = Frame {
                start: 0,
                cursor: 0,
                end: 0,
                _pad: 0,
            };
            exec_into(
                &self.tys,
                self.tys.len(),
                &self.nodes,
                &self.roots,
                self.nodes.len(),
                root,
                &[0xff; 4],
                &[0xff; 4],
                &mut vec![0; cells],
                &mut vec![empty; frames],
                &mut vec![empty; frames],
                &mut vec![CallStep { tag: 0, arg: 0 }; stack],
                steps,
            )
        }
    }

    fn raw(op: u32, left: u32, right: u32, src_ty: u32, tgt_ty: u32) -> Node {
        Node {
            op,
            left,
            right,
            src_ty,
            tgt_ty,
            aux0: 0,
            aux1: 0,
            aux2: 0,
        }
    }

    fn ty(tag: u32, left: u32, right: u32, bit_width: u32) -> TyEntry {
        TyEntry {
            tag,
            left,
            right,
            bit_width,
        }
    }

    const ROOTS: NodeRoots = NodeRoots {
        cmr: [7; 32],
        imr: [0; 32],
        ihr: [0; 32],
        amr: [0; 32],
    };

    #[test]
    fn hostile_inputs() {
        // Types: 0 = 1, 1 = 2, 2 = 2 × 2, 3 = 2^8 stand-in (width 8, not a
        // product), 4 = invalid tag, 5 = width u32::MAX, 6 = 1 × 1.
        let tys = vec![
            ty(TY_UNIT, 0, 0, 0),
            ty(TY_SUM, 0, 0, 1),
            ty(TY_PROD, 1, 1, 2),
            ty(TY_UNIT, 0, 0, 8),
            ty(9, 0, 0, 0),
            ty(TY_UNIT, 0, 0, u32::MAX),
            ty(TY_PROD, 0, 0, 0),
        ];
        let mk = |nodes: Vec<Node>| Raw {
            tys: tys.clone(),
            roots: vec![ROOTS; nodes.len()],
            nodes,
        };
        let big = |r: &Raw, root: u32| r.run(root, 64, 8, 16, 1000);

        // Cycles: a `take` loop exhausts the fuel; `pair` and `comp` loops
        // exhaust the call stack, frames, or cells.
        let r = mk(vec![raw(OP_TAKE, 0, 0, 0, 0)]);
        assert_eq!(big(&r, 0), Err(ExecError::StepLimitExceeded));
        let r = mk(vec![raw(OP_PAIR, 0, 0, 0, 0)]);
        assert_eq!(big(&r, 0), Err(ExecError::OutOfBounds));
        let r = mk(vec![raw(OP_COMP, 0, 0, 1, 1)]);
        assert_eq!(big(&r, 0), Err(ExecError::OutOfBounds));
        let r = mk(vec![raw(OP_UNIT, 0, 0, 0, 0), raw(OP_DROP, 1, 0, 2, 0)]);
        assert_eq!(
            r.run(1, 64, 8, 1 << 12, u32::MAX),
            Err(ExecError::OutOfBounds)
        );
        assert_eq!(
            r.run(1, 64, 8, 16, 0),
            Err(ExecError::StepLimitExceeded),
            "no fuel"
        );

        // Argument checks.
        let r = mk(vec![raw(OP_UNIT, 0, 0, 0, 0)]);
        assert_eq!(r.run(0, 0, 2, 1, 1).map(|f| f.end), Ok(0));
        assert_eq!(
            r.run(1, 0, 2, 1, 1),
            Err(ExecError::OutOfBounds),
            "root past node_len"
        );
        assert_eq!(
            r.run(0, 0, 1, 1, 1),
            Err(ExecError::OutOfBounds),
            "one frame slot"
        );
        assert_eq!(
            r.run(0, 0, 2, 0, 1),
            Err(ExecError::OutOfBounds),
            "no stack"
        );
        let empty = Frame {
            start: 0,
            cursor: 0,
            end: 0,
            _pad: 0,
        };
        let call = |ty_len: usize, node_len: usize, roots: &[NodeRoots]| {
            exec_into(
                &r.tys,
                ty_len,
                &r.nodes,
                roots,
                node_len,
                0,
                &[],
                &[],
                &mut [],
                &mut [empty; 2],
                &mut [empty; 2],
                &mut [CallStep { tag: 0, arg: 0 }],
                1,
            )
        };
        assert_eq!(
            call(r.tys.len() + 1, 1, &r.roots),
            Err(ExecError::OutOfBounds)
        );
        assert_eq!(
            call(r.tys.len(), 2, &[ROOTS; 2]),
            Err(ExecError::OutOfBounds)
        );
        assert_eq!(call(r.tys.len(), 1, &[]), Err(ExecError::OutOfBounds));
        assert_eq!(call(0, 1, &r.roots), Err(ExecError::InvalidNode));

        // Cells too short for the input and output, or widths that overflow.
        let r = mk(vec![raw(OP_IDEN, 0, 0, 3, 3)]);
        assert_eq!(r.run(0, 2, 2, 1, 1).map(|f| (f.start, f.end)), Ok((8, 16)));
        assert_eq!(r.run(0, 1, 2, 1, 1), Err(ExecError::OutOfBounds));
        let r = mk(vec![raw(OP_IDEN, 0, 0, 5, 1), raw(OP_UNIT, 0, 0, 5, 5)]);
        assert_eq!(big(&r, 0), Err(ExecError::OutOfBounds));
        assert_eq!(big(&r, 1), Err(ExecError::OutOfBounds));

        // Invalid nodes: bad child, type index, tag, shape, op, witness length.
        let cases = [
            (raw(OP_INJL, 7, 0, 0, 1), "child past node_len"),
            (raw(OP_IDEN, 0, 0, 7, 7), "type past ty_len"),
            (raw(OP_INJL, 0, 0, 0, 2), "injl target not a sum"),
            (raw(OP_INJR, 0, 0, 0, 4), "invalid tag"),
            (raw(OP_DROP, 0, 0, 1, 0), "drop source not a product"),
            (raw(OP_CASE, 0, 0, 1, 0), "case source not a product"),
            (
                raw(OP_ASSERTL, 0, 0, 6, 0),
                "assertl source not (A + B) × C",
            ),
            (raw(16, 0, 0, 0, 0), "unknown op"),
            (raw(OP_WITNESS, 0, 7, 0, 3), "witness length mismatch"),
            (raw(OP_DISCONNECT, 0, 0, 0, 0), "disconnect width mismatch"),
            (
                raw(OP_DISCONNECT, 0, 9, 0, 0),
                "disconnect child past node_len",
            ),
        ];
        for (n, name) in cases {
            let r = mk(vec![raw(OP_UNIT, 0, 0, 0, 2), n]);
            assert_eq!(big(&r, 1), Err(ExecError::InvalidNode), "{name}");
        }
        let r = mk(vec![raw(OP_WITNESS, 30, 8, 0, 3)]);
        assert_eq!(
            big(&r, 0),
            Err(ExecError::OutOfBounds),
            "witness past buffer"
        );
        let r = mk(vec![raw(OP_WITNESS, 0, 8, 0, 3)]);
        assert_eq!(big(&r, 0).map(|f| f.end), Ok(8));

        // Frame order: an output that is never written, and a `comp` whose
        // left child leaves the intermediate frame partly empty.
        let r = mk(vec![raw(OP_UNIT, 0, 0, 0, 3)]);
        assert_eq!(big(&r, 0), Err(ExecError::FrameOrder));
        let r = mk(vec![
            raw(OP_UNIT, 0, 0, 0, 3),
            raw(OP_UNIT, 0, 0, 3, 0),
            raw(OP_COMP, 0, 1, 0, 0),
        ]);
        assert_eq!(big(&r, 2), Err(ExecError::FrameOrder));

        // Jets and `fail`.
        let r = mk(vec![raw(OP_JET, 0, 0, 0, 0), raw(OP_FAIL, 0, 0, 0, 0)]);
        assert_eq!(big(&r, 0), Err(ExecError::UnsupportedJet));
        assert_eq!(big(&r, 1), Err(ExecError::FailNode));
    }

    /// Random arenas, buffers, and fuel never panic.
    #[test]
    fn fuzz_never_panics() {
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = move |m: u32| -> u32 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % u64::from(m)) as u32
        };
        let empty = Frame {
            start: 0,
            cursor: 0,
            end: 0,
            _pad: 0,
        };
        let mut oks = 0;
        for _ in 0..20_000 {
            let ty_n = next(8) as usize + 1;
            let tys: Vec<TyEntry> = (0..ty_n)
                .map(|_| {
                    let w = if next(16) == 0 {
                        u32::MAX - next(300)
                    } else {
                        next(300)
                    };
                    ty(next(4), next(9), next(9), w)
                })
                .collect();
            let node_n = next(8) as usize + 1;
            let nodes: Vec<Node> = (0..node_n)
                .map(|_| Node {
                    op: next(17),
                    left: next(9),
                    right: next(40),
                    src_ty: next(9),
                    tgt_ty: next(9),
                    aux0: next(4),
                    aux1: 0,
                    aux2: 0,
                })
                .collect();
            let roots = vec![ROOTS; next(node_n as u32 + 1) as usize];
            let ty_len = next(ty_n as u32 + 2) as usize;
            let node_len = next(node_n as u32 + 2) as usize;
            let mut cells = vec![0u8; next(80) as usize];
            let mut read = vec![empty; next(6) as usize];
            let mut write = vec![empty; next(6) as usize];
            let mut stack = vec![CallStep { tag: 0, arg: 0 }; next(12) as usize];
            let witness = vec![0x5a; next(8) as usize];
            let words = vec![0xa5; next(8) as usize];
            let res = exec_into(
                &tys,
                ty_len,
                &nodes,
                &roots,
                node_len,
                next(node_n as u32 + 1),
                &witness,
                &words,
                &mut cells,
                &mut read,
                &mut write,
                &mut stack,
                next(400),
            );
            if let Ok(f) = res {
                oks += 1;
                assert!(f.start <= f.end && f.cursor == f.end);
                assert!(f.end as usize <= cells.len() * 8);
            }

            let nb = NodeBounds {
                extra_cells: next(5),
                extra_frames: next(5),
                cost: next(500),
                max_stack: next(5),
            };
            let bounds = vec![nb; next(node_n as u32 + 1) as usize];
            let jets = [next(1000), u32::MAX];
            let _ = node_bounds_step(
                &tys,
                ty_len,
                &nodes,
                &bounds,
                next(node_n as u32 + 1) as usize,
                &jets,
            );
            let mut out = vec![nb; next(node_n as u32 + 1) as usize];
            let _ = compute_bounds_into(&tys, ty_len, &nodes, node_len, &jets, &mut out);
        }
        assert!(oks > 0, "some random programs run to completion");
    }
}
