//! Zero-allocation static resource analysis of a node arena, matching
//! `NodeBounds` in `rust-simplicity/src/analysis.rs` and `nodeBounds` in
//! `Spec/StaticAnalysis.lean`.
//!
//! [`compute_bounds_into`] fills a caller-owned `bounds` slice in topological
//! order: `bounds[i]` is [`node_bounds_step`] of node `i` over the bounds of its
//! (earlier) children. A root node `A ⊢ B` then needs at most
//! [`total_cells`] Bit Machine cells (`|A| + |B| + extra_cells`),
//! [`total_frames`] live frames ([`IO_EXTRA_FRAMES`]` + extra_frames`), and
//! `max_stack` call-stack slots in [`crate::bit_machine::exec_into`].
//!
//! `extra_cells`, `extra_frames`, and `cost` follow the upstream recurrences for
//! all 16 combinators. `max_stack` is the peak number of live
//! [`CallStep`](crate::bit_machine::CallStep)s while `exec_into` runs the node,
//! counting the node's own `Goto` entry:
//!
//! | combinator                                     | `max_stack`                          |
//! |------------------------------------------------|--------------------------------------|
//! | `iden`, `unit`, `witness`, `fail`, `word`, jet | `1`                                  |
//! | `injl t`, `injr t`, `take t`                   | `t`                                  |
//! | `drop t`, `assertl t _`, `assertr _ t`         | `1 + t`                              |
//! | `case s t`                                     | `1 + max(s, t)`                      |
//! | `pair s t`                                     | `max(1 + s, t)`                      |
//! | `comp s t`                                     | `max(3 + s, 1 + t)`                  |
//! | `disconnect s t`                               | `max(5 + s, 2 + t)`                  |
//!
//! # Arithmetic
//!
//! Two choices differ from `rust-simplicity` on inputs near the integer limits,
//! and agree with it everywhere else:
//!
//! - `extra_cells`, `extra_frames`, `max_stack`, [`total_cells`], and
//!   [`total_frames`] use `checked_add` and fail with
//!   [`AnalysisError::Overflow`], where upstream adds unchecked `usize`s.
//! - Bit widths stay `u32` (at most [`MAX_CELLS`](crate::types::MAX_CELLS)) and
//!   `cost` uses `saturating_add`, so it equals `min(costBound, u32::MAX)`;
//!   upstream truncates widths with `bit_width as u32` in `Cost::of_type` before
//!   its saturating `Cost` addition.
//!
//! Every function is written for Hax/Charon/Aeneas extraction (guarded slice
//! indices, no iterators, closures, recursion, `?`, `unwrap`, or allocation).
//! Track B also proves linked machine code for [`is_consensus_cost_valid`],
//! [`total_frames`], and [`total_cells`]; full traversal is proved in Track A.

#![forbid(unsafe_code)]
#![allow(
    clippy::question_mark,
    reason = "explicit `match` keeps extraction free of `Try`/`FromResidual` calls"
)]

use crate::node::{
    Node, OP_ASSERTL, OP_ASSERTR, OP_CASE, OP_COMP, OP_DISCONNECT, OP_DROP, OP_FAIL, OP_IDEN,
    OP_INJL, OP_INJR, OP_JET, OP_PAIR, OP_TAKE, OP_UNIT, OP_WITNESS, OP_WORD,
};
use crate::types::{TY_PROD, TyEntry};

/// Fixed cost of every executed combinator, in milliweight (`Cost::OVERHEAD`).
pub const COST_OVERHEAD: u32 = 100;
/// Frames of a root's input and output (`analysis::IO_EXTRA_FRAMES`).
pub const IO_EXTRA_FRAMES: u32 = 2;
/// Largest cost allowed by consensus, in milliweight (`Cost::CONSENSUS_MAX`).
pub const CONSENSUS_MAX_COST: u32 = 4_000_050_000;

/// Static Bit Machine resource bounds of one node.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
#[repr(C)]
pub struct NodeBounds {
    /// Cells needed beyond the root's input and output.
    pub extra_cells: u32,
    /// Live frames needed beyond the root's [`IO_EXTRA_FRAMES`].
    pub extra_frames: u32,
    /// Worst-case CPU cost in milliweight, saturated at `u32::MAX`.
    pub cost: u32,
    /// Peak live call-stack entries of `exec_into`, at least `1`.
    pub max_stack: u32,
}

/// Static analysis errors.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
#[repr(u8)]
pub enum AnalysisError {
    /// A length exceeds its slice, or the node index is past `nodes`.
    OutOfBounds = 1,
    /// A type index is not below `ty_len`, a type has an invalid tag, or a
    /// `disconnect` target is not a product.
    InvalidType = 2,
    /// A child index is not below the node's own index.
    InvalidChild = 3,
    /// The node's `op` is not an `OP_*` tag.
    InvalidOp = 4,
    /// A jet identifier is not below `jet_costs.len()`.
    InvalidJet = 5,
    /// A cell, frame, or stack bound does not fit a `u32`.
    Overflow = 6,
}

/// The larger of `a` and `b`.
fn max(a: u32, b: u32) -> u32 {
    if a > b { a } else { b }
}

/// `a + b`, or `Overflow`.
fn add(a: u32, b: u32) -> Result<u32, AnalysisError> {
    match a.checked_add(b) {
        Some(s) => Ok(s),
        None => Err(AnalysisError::Overflow),
    }
}

/// `COST_OVERHEAD + a`, saturating.
fn cost1(a: u32) -> u32 {
    COST_OVERHEAD.saturating_add(a)
}

/// `COST_OVERHEAD + a + b`, saturating.
fn cost2(a: u32, b: u32) -> u32 {
    cost1(a).saturating_add(b)
}

/// `COST_OVERHEAD + a + b + c`, saturating.
fn cost3(a: u32, b: u32, c: u32) -> u32 {
    cost2(a, b).saturating_add(c)
}

/// Bounds of a childless node.
fn leaf(extra_cells: u32, cost: u32) -> NodeBounds {
    NodeBounds {
        extra_cells,
        extra_frames: 0,
        cost,
        max_stack: 1,
    }
}

/// `tys[idx]`: `OutOfBounds` if `ty_len > tys.len()`, `InvalidType` if
/// `idx >= ty_len` or its tag is not a `TY_*` tag.
fn ty_entry(tys: &[TyEntry], ty_len: usize, idx: u32) -> Result<TyEntry, AnalysisError> {
    let i = idx as usize;
    if ty_len > tys.len() {
        return Err(AnalysisError::OutOfBounds);
    }
    if i >= ty_len {
        return Err(AnalysisError::InvalidType);
    }
    if i >= tys.len() {
        return Err(AnalysisError::OutOfBounds);
    }
    let e = tys[i];
    if e.tag > TY_PROD {
        return Err(AnalysisError::InvalidType);
    }
    Ok(e)
}

/// Bit width of `tys[idx]`.
fn ty_width(tys: &[TyEntry], ty_len: usize, idx: u32) -> Result<u32, AnalysisError> {
    match ty_entry(tys, ty_len, idx) {
        Ok(e) => Ok(e.bit_width),
        Err(e) => Err(e),
    }
}

/// Node `c` and its bounds, for a child of node `i`: `InvalidChild` unless
/// `c < i`.
fn child(
    nodes: &[Node],
    bounds: &[NodeBounds],
    i: usize,
    c: u32,
) -> Result<(Node, NodeBounds), AnalysisError> {
    let j = c as usize;
    if j >= i {
        return Err(AnalysisError::InvalidChild);
    }
    if j >= nodes.len() || j >= bounds.len() {
        return Err(AnalysisError::OutOfBounds);
    }
    Ok((nodes[j], bounds[j]))
}

/// Bounds of `injl t`, `injr t`, `take t` (`stack = 0`), and `drop t`,
/// `assertl t _`, `assertr _ t` (`stack = 1`).
fn unary(t: NodeBounds, stack: u32) -> Result<NodeBounds, AnalysisError> {
    match add(stack, t.max_stack) {
        Ok(max_stack) => Ok(NodeBounds {
            extra_cells: t.extra_cells,
            extra_frames: t.extra_frames,
            cost: cost1(t.cost),
            max_stack,
        }),
        Err(e) => Err(e),
    }
}

/// Bounds of `comp s t` with intermediate type width `mid`.
fn comp(s: NodeBounds, t: NodeBounds, mid: u32) -> Result<NodeBounds, AnalysisError> {
    let extra_cells = match add(mid, max(s.extra_cells, t.extra_cells)) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let extra_frames = match add(1, max(s.extra_frames, t.extra_frames)) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ls = match add(3, s.max_stack) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let rs = match add(1, t.max_stack) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    Ok(NodeBounds {
        extra_cells,
        extra_frames,
        cost: cost3(mid, s.cost, t.cost),
        max_stack: max(ls, rs),
    })
}

/// Bounds of `case s t`.
fn case(s: NodeBounds, t: NodeBounds) -> Result<NodeBounds, AnalysisError> {
    match add(1, max(s.max_stack, t.max_stack)) {
        Ok(max_stack) => Ok(NodeBounds {
            extra_cells: max(s.extra_cells, t.extra_cells),
            extra_frames: max(s.extra_frames, t.extra_frames),
            cost: cost1(max(s.cost, t.cost)),
            max_stack,
        }),
        Err(e) => Err(e),
    }
}

/// Bounds of `pair s t`.
fn pair(s: NodeBounds, t: NodeBounds) -> Result<NodeBounds, AnalysisError> {
    match add(1, s.max_stack) {
        Ok(ls) => Ok(NodeBounds {
            extra_cells: max(s.extra_cells, t.extra_cells),
            extra_frames: max(s.extra_frames, t.extra_frames),
            cost: cost2(s.cost, t.cost),
            max_stack: max(ls, t.max_stack),
        }),
        Err(e) => Err(e),
    }
}

/// Bounds of `disconnect s t : A ⊢ B × D` with `s : 2^256 × A ⊢ B × C`, where
/// `src = |2^256 × A|`, `tgt = |B × C|`, and `b = |B|`.
fn disconnect(
    s: NodeBounds,
    t: NodeBounds,
    src: u32,
    tgt: u32,
    b: u32,
) -> Result<NodeBounds, AnalysisError> {
    let io = match add(src, tgt) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let extra_cells = match add(io, max(s.extra_cells, t.extra_cells)) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let extra_frames = match add(2, max(s.extra_frames, t.extra_frames)) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ls = match add(5, s.max_stack) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let rs = match add(2, t.max_stack) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let cost = cost3(src, src, tgt)
        .saturating_add(b)
        .saturating_add(s.cost)
        .saturating_add(t.cost);
    Ok(NodeBounds {
        extra_cells,
        extra_frames,
        cost,
        max_stack: max(ls, rs),
    })
}

/// Bounds of node `i` of `nodes`, given `bounds[c]` for each child `c < i`
/// and the cost of jet `j` as `jet_costs[j]`.
pub fn node_bounds_step(
    tys: &[TyEntry],
    ty_len: usize,
    nodes: &[Node],
    bounds: &[NodeBounds],
    i: usize,
    jet_costs: &[u32],
) -> Result<NodeBounds, AnalysisError> {
    if i >= nodes.len() {
        return Err(AnalysisError::OutOfBounds);
    }
    let node = nodes[i];
    let op = node.op;
    if op == OP_IDEN {
        match ty_width(tys, ty_len, node.src_ty) {
            Ok(w) => Ok(leaf(0, cost1(w))),
            Err(e) => Err(e),
        }
    } else if op == OP_UNIT {
        Ok(leaf(0, COST_OVERHEAD))
    } else if op == OP_INJL || op == OP_INJR || op == OP_TAKE {
        match child(nodes, bounds, i, node.left) {
            Ok((_, t)) => unary(t, 0),
            Err(e) => Err(e),
        }
    } else if op == OP_DROP || op == OP_ASSERTL {
        match child(nodes, bounds, i, node.left) {
            Ok((_, t)) => unary(t, 1),
            Err(e) => Err(e),
        }
    } else if op == OP_ASSERTR {
        match child(nodes, bounds, i, node.right) {
            Ok((_, t)) => unary(t, 1),
            Err(e) => Err(e),
        }
    } else if op == OP_COMP || op == OP_CASE || op == OP_PAIR || op == OP_DISCONNECT {
        let (ls, s) = match child(nodes, bounds, i, node.left) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        let (_, t) = match child(nodes, bounds, i, node.right) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        if op == OP_COMP {
            match ty_width(tys, ty_len, ls.tgt_ty) {
                Ok(mid) => comp(s, t, mid),
                Err(e) => Err(e),
            }
        } else if op == OP_CASE {
            case(s, t)
        } else if op == OP_PAIR {
            pair(s, t)
        } else {
            let src = match ty_width(tys, ty_len, ls.src_ty) {
                Ok(w) => w,
                Err(e) => return Err(e),
            };
            let tgt = match ty_entry(tys, ty_len, ls.tgt_ty) {
                Ok(e) => e,
                Err(e) => return Err(e),
            };
            if tgt.tag != TY_PROD {
                return Err(AnalysisError::InvalidType);
            }
            match ty_width(tys, ty_len, tgt.left) {
                Ok(b) => disconnect(s, t, src, tgt.bit_width, b),
                Err(e) => Err(e),
            }
        }
    } else if op == OP_WITNESS {
        match ty_width(tys, ty_len, node.tgt_ty) {
            Ok(w) => Ok(leaf(w, cost1(w))),
            Err(e) => Err(e),
        }
    } else if op == OP_FAIL {
        Ok(leaf(0, 0))
    } else if op == OP_WORD {
        match ty_width(tys, ty_len, node.tgt_ty) {
            Ok(w) => Ok(leaf(0, cost1(w))),
            Err(e) => Err(e),
        }
    } else if op == OP_JET {
        let j = node.aux0 as usize;
        if j >= jet_costs.len() {
            return Err(AnalysisError::InvalidJet);
        }
        Ok(leaf(0, cost1(jet_costs[j])))
    } else {
        Err(AnalysisError::InvalidOp)
    }
}

/// Fills `bounds[..node_len]` with [`node_bounds_step`] of each node of
/// `nodes[..node_len]`, in order. On error `bounds[..node_len]` is partially
/// written.
pub fn compute_bounds_into(
    tys: &[TyEntry],
    ty_len: usize,
    nodes: &[Node],
    node_len: usize,
    jet_costs: &[u32],
    bounds: &mut [NodeBounds],
) -> Result<(), AnalysisError> {
    if ty_len > tys.len() || node_len > nodes.len() || node_len > bounds.len() {
        return Err(AnalysisError::OutOfBounds);
    }
    let mut res = Ok(());
    let mut i = 0;
    while i < node_len {
        match node_bounds_step(tys, ty_len, nodes, bounds, i, jet_costs) {
            Ok(b) => {
                if i >= bounds.len() {
                    res = Err(AnalysisError::OutOfBounds);
                    break;
                }
                bounds[i] = b;
            }
            Err(e) => {
                res = Err(e);
                break;
            }
        }
        i += 1;
    }
    res
}

/// Cells needed to run root `node : A ⊢ B` with bounds `b`:
/// `|A| + |B| + b.extra_cells`.
pub fn total_cells(
    tys: &[TyEntry],
    ty_len: usize,
    node: Node,
    b: NodeBounds,
) -> Result<u32, AnalysisError> {
    let src = match ty_width(tys, ty_len, node.src_ty) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let tgt = match ty_width(tys, ty_len, node.tgt_ty) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    match add(src, tgt) {
        Ok(io) => add(io, b.extra_cells),
        Err(e) => Err(e),
    }
}

/// Live frames needed to run a root with bounds `b`:
/// `IO_EXTRA_FRAMES + b.extra_frames`.
pub fn total_frames(b: NodeBounds) -> Result<u32, AnalysisError> {
    add(IO_EXTRA_FRAMES, b.extra_frames)
}

/// Whether `cost` is within [`CONSENSUS_MAX_COST`].
#[must_use]
pub fn is_consensus_cost_valid(cost: u32) -> bool {
    cost <= CONSENSUS_MAX_COST
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_arena::{Arena, ZERO_BOUNDS, ZERO_NODE};
    use crate::types::{TY_SUM, TY_UNIT};

    fn nb(extra_cells: u32, extra_frames: u32, cost: u32, max_stack: u32) -> NodeBounds {
        NodeBounds {
            extra_cells,
            extra_frames,
            cost,
            max_stack,
        }
    }
    fn raw(op: u32, left: u32, right: u32, src_ty: u32, tgt_ty: u32, aux0: u32) -> Node {
        Node {
            op,
            left,
            right,
            src_ty,
            tgt_ty,
            aux0,
            ..ZERO_NODE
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

    #[test]
    fn bounds_and_vectors() {
        assert_eq!(core::mem::size_of::<NodeBounds>(), 16);
        assert_eq!(core::mem::align_of::<NodeBounds>(), 4);
        assert_eq!(core::mem::size_of::<AnalysisError>(), 1);
        for (c, ok) in [
            (0, true),
            (CONSENSUS_MAX_COST, true),
            (CONSENSUS_MAX_COST + 1, false),
            (u32::MAX, false),
        ] {
            assert_eq!(is_consensus_cost_valid(c), ok);
        }

        let mut a = Arena::new();
        let (one, w2, w3, w5) = (a.one, a.word(2), a.word(3), a.word(5));
        let (s32, p32, s12) = (a.sum(w3, w2), a.prod(w3, w2), a.sum(one, w2));
        let (case_ty, p13) = (a.prod(s12, w3), a.prod(one, w3));
        let (p23, p3u) = (a.prod(w2, w3), a.prod(w3, one));
        let (iden3, iden2, unit3) = (a.iden(w3), a.iden(w2), a.unit(w3));
        let (injl, injr) = (a.injl(iden3, s32), a.injr(iden2, s32));
        let (take, drop, word3) = (
            a.take(iden3, p32),
            a.drop(iden2, p32),
            a.const_word(w3, 3, 0),
        );
        let (comp, s, comp33) = (
            a.comp(word3, iden3),
            a.drop(iden3, p13),
            a.comp(iden3, iden3),
        );
        let t = a.drop(comp33, p23);
        let (case, assertl, assertr) = (
            a.case(s, t, case_ty),
            a.assertl(s, case_ty),
            a.assertr(t, case_ty),
        );
        let (pair, witness, fail) = (
            a.pair(iden3, unit3, p3u),
            a.witness(one, w5, 0, 32),
            a.fail(one, w5),
        );
        let (word5, jet) = (a.const_word(w5, 5, 0), a.jet(w5, w3, 1));
        let b = a.bounds(&[7, 5000]);
        for (i, want) in [
            (iden3, nb(0, 0, 108, 1)),
            (iden2, nb(0, 0, 104, 1)),
            (unit3, nb(0, 0, 100, 1)),
            (injl, nb(0, 0, 208, 1)),
            (injr, nb(0, 0, 204, 1)),
            (take, nb(0, 0, 208, 1)),
            (drop, nb(0, 0, 204, 2)),
            (word3, nb(0, 0, 108, 1)),
            (comp, nb(8, 1, 324, 4)),
            (s, nb(0, 0, 208, 2)),
            (comp33, nb(8, 1, 324, 4)),
            (t, nb(8, 1, 424, 5)),
            (case, nb(8, 1, 524, 6)),
            (assertl, nb(0, 0, 308, 3)),
            (assertr, nb(8, 1, 524, 6)),
            (pair, nb(0, 0, 308, 2)),
            (witness, nb(32, 0, 132, 1)),
            (fail, nb(0, 0, 0, 1)),
            (word5, nb(0, 0, 132, 1)),
            (jet, nb(0, 0, 5100, 1)),
        ] {
            assert_eq!(b[i as usize], want, "node {i}");
        }
        assert_eq!(a.node_len, b.len());
        assert_eq!(
            total_cells(&a.tys, a.ty_len, a.node(comp), b[comp as usize]),
            Ok(16)
        );
        assert_eq!(total_frames(b[comp as usize]), Ok(3));

        let mut a = Arena::new();
        let (one, w8) = (a.one, a.word(8));
        let (two, t_ty) = (a.sum(one, one), a.prod(w8, one));
        let iden = a.iden(w8);
        let (take, unit) = (a.take(iden, t_ty), a.unit(t_ty));
        let (s, u1) = (a.pair(take, unit, t_ty), a.unit(one));
        let (t, bd) = (a.injl(u1, two), a.prod(w8, two));
        let d = a.disconnect(s, t, bd);
        let (w3, p11, pc) = (a.word(3), a.prod(one, one), a.prod(two, one));
        let w = a.witness(one, w3, 0, 8);
        let (dw, f) = (a.drop(w, p11), a.fail(p11, w3));
        let c = a.case(dw, f, pc);
        let id1 = a.iden(one);
        let cp2 = a.comp(id1, id1);
        let cp3 = a.comp(cp2, cp2);
        let main = a.comp(cp3, cp2);
        let all = a.bounds(&[]);
        for (i, want) in [
            (s, nb(0, 0, 656, 2)),
            (t, nb(0, 0, 200, 1)),
            (d, nb(512, 2, 1980, 7)),
            (w, nb(8, 0, 108, 1)),
            (f, nb(0, 0, 0, 1)),
            (c, nb(8, 0, 308, 3)),
            (cp2, nb(0, 1, 300, 4)),
            (cp3, nb(0, 2, 700, 7)),
            (main, nb(0, 3, 1100, 10)),
        ] {
            assert_eq!(all[i as usize], want);
        }
        assert_eq!(
            total_cells(&a.tys, a.ty_len, a.node(d), all[d as usize]),
            Ok(769)
        );
        assert_eq!(total_frames(all[d as usize]), Ok(4));
    }

    #[test]
    fn overflow_and_errors() {
        use AnalysisError::*;
        let mut a = Arena::new();
        let w30 = a.word(30);
        let mut c = a.iden(w30);
        for _ in 0..3 {
            c = a.comp(c, c);
        }
        let ok = a.bounds(&[])[c as usize];
        assert_eq!((ok.extra_cells, ok.cost), (3 << 30, u32::MAX));
        let top = a.comp(c, c);
        let mut out = vec![ZERO_BOUNDS; a.node_len];
        let res = compute_bounds_into(&a.tys, a.ty_len, &a.nodes, a.node_len, &[], &mut out);
        assert_eq!(res, Err(Overflow));
        assert_eq!((out[c as usize], top as usize), (ok, a.node_len - 1));
        assert_eq!(total_cells(&a.tys, a.ty_len, a.node(c), ok), Err(Overflow));

        let tys = [
            ty(TY_UNIT, 0, 0, 0),
            ty(TY_SUM, 0, 0, 1),
            ty(TY_PROD, 0, 0, u32::MAX - 1),
            ty(TY_PROD, 1, 0, u32::MAX),
        ];
        let step = |op, src, tgt, child| {
            let nodes = [raw(OP_IDEN, 0, 0, src, tgt, 0), raw(op, 0, 0, src, tgt, 0)];
            node_bounds_step(&tys, tys.len(), &nodes, &[child], 1, &[])
        };
        let (cmax, fmax) = (nb(u32::MAX, 0, 0, 1), nb(0, u32::MAX, 0, 1));
        let (smax, sm2) = (nb(0, 0, 0, u32::MAX), nb(0, 0, 0, u32::MAX - 2));
        let costmax = nb(0, 0, u32::MAX - 10, 1);
        for (op, src, tgt, ch) in [
            (OP_COMP, 0, 1, cmax),
            (OP_COMP, 0, 0, fmax),
            (OP_COMP, 0, 0, sm2),
            (OP_CASE, 0, 0, smax),
            (OP_PAIR, 0, 0, smax),
            (OP_DROP, 0, 0, smax),
            (OP_ASSERTL, 0, 0, smax),
            (OP_DISCONNECT, 1, 3, nb(0, 0, 0, 1)),
        ] {
            assert_eq!(step(op, src, tgt, ch), Err(Overflow));
        }
        assert_eq!(
            step(OP_COMP, 0, 0, cmax).map(|b| b.extra_cells),
            Ok(u32::MAX)
        );
        assert_eq!(step(OP_TAKE, 0, 0, smax).map(|b| b.max_stack), Ok(u32::MAX));
        let d = |child| {
            let nodes = [
                raw(OP_IDEN, 0, 0, 1, 1, 0),
                raw(OP_DISCONNECT, 0, 0, 0, 0, 0),
            ];
            let dtys = [ty(TY_UNIT, 0, 0, 0), ty(TY_PROD, 0, 0, 2)];
            node_bounds_step(&dtys, 2, &nodes, &[child], 1, &[])
        };
        assert_eq!(d(nb(0, 0, 0, 1)), Ok(nb(4, 2, 106, 6)));
        assert_eq!(
            d(nb(u32::MAX - 4, 0, 0, 1)).map(|b| b.extra_cells),
            Ok(u32::MAX)
        );
        for ch in [
            nb(u32::MAX - 3, 0, 0, 1),
            nb(0, u32::MAX - 1, 0, 1),
            nb(0, 0, 0, u32::MAX - 4),
        ] {
            assert_eq!(d(ch), Err(Overflow));
        }
        for r in [
            step(OP_INJL, 0, 0, costmax),
            step(OP_PAIR, 0, 0, costmax),
            step(OP_IDEN, 2, 2, nb(0, 0, 0, 1)),
            d(costmax),
        ] {
            assert_eq!(r.map(|b| b.cost), Ok(u32::MAX));
        }
        let j = [raw(OP_JET, 0, 0, 0, 0, 0)];
        assert_eq!(
            node_bounds_step(&tys, 4, &j, &[], 0, &[u32::MAX]),
            Ok(nb(0, 0, u32::MAX, 1))
        );
        let n21 = raw(OP_IDEN, 0, 0, 2, 1, 0);
        assert_eq!(total_cells(&tys, 4, n21, nb(0, 0, 0, 1)), Ok(u32::MAX));
        assert_eq!(total_cells(&tys, 4, n21, nb(1, 0, 0, 1)), Err(Overflow));
        assert_eq!(
            total_cells(&tys, 4, raw(OP_IDEN, 0, 0, 3, 1, 0), nb(0, 0, 0, 1)),
            Err(Overflow)
        );
        assert_eq!(total_frames(nb(0, u32::MAX - 2, 0, 1)), Ok(u32::MAX));
        assert_eq!(total_frames(nb(0, u32::MAX - 1, 0, 1)), Err(Overflow));

        let tys = [
            ty(TY_UNIT, 0, 0, 0),
            ty(TY_SUM, 0, 0, 1),
            ty(3, 0, 0, 0),
            ty(TY_SUM, 0, 1, 2),
        ];
        let leaf = nb(0, 0, 100, 1);
        let run = |ns: &[Node], i, bs: &[NodeBounds], js: &[u32]| {
            node_bounds_step(&tys, 4, ns, bs, i, js)
        };
        let (unit, injl) = (raw(OP_UNIT, 0, 0, 0, 0, 0), raw(OP_INJL, 0, 0, 0, 1, 0));
        assert_eq!(run(&[unit], 1, &[], &[]), Err(OutOfBounds));
        let id0 = [raw(OP_IDEN, 0, 0, 0, 0, 0)];
        assert_eq!(
            node_bounds_step(&tys, 5, &id0, &[], 0, &[]),
            Err(OutOfBounds)
        );
        assert_eq!(run(&[unit, injl], 1, &[], &[]), Err(OutOfBounds));
        assert_eq!(run(&[unit, injl], 1, &[leaf], &[]), Ok(nb(0, 0, 200, 1)));
        for n in [
            raw(OP_IDEN, 0, 0, 4, 4, 0),
            raw(OP_IDEN, 0, 0, 2, 2, 0),
            raw(OP_WITNESS, 0, 0, 0, 9, 0),
            raw(OP_WORD, 0, 0, 0, 2, 0),
        ] {
            assert_eq!(run(&[n], 0, &[], &[]), Err(InvalidType));
        }
        let d_bad = [
            raw(OP_IDEN, 0, 0, 1, 1, 0),
            raw(OP_DISCONNECT, 0, 0, 0, 0, 0),
        ];
        let c_bad = [raw(OP_IDEN, 0, 0, 0, 7, 0), raw(OP_COMP, 0, 0, 0, 0, 0)];
        assert_eq!(run(&d_bad, 1, &[leaf], &[]), Err(InvalidType));
        assert_eq!(run(&c_bad, 1, &[leaf], &[]), Err(InvalidType));
        for (op, l, r) in [
            (OP_INJL, 1, 0),
            (OP_TAKE, 2, 0),
            (OP_DROP, 1, 0),
            (OP_ASSERTL, 1, 0),
            (OP_ASSERTR, 0, 1),
            (OP_COMP, 0, 1),
            (OP_CASE, 1, 0),
            (OP_PAIR, 0, u32::MAX),
            (OP_DISCONNECT, 1, 0),
        ] {
            assert_eq!(
                run(&[unit, raw(op, l, r, 0, 0, 0)], 1, &[leaf, leaf], &[]),
                Err(InvalidChild)
            );
        }
        for op in [16, 17, u32::MAX] {
            assert_eq!(run(&[raw(op, 0, 0, 0, 0, 0)], 0, &[], &[]), Err(InvalidOp));
        }
        let jet = raw(OP_JET, 0, 0, 0, 0, 2);
        assert_eq!(run(&[jet], 0, &[], &[1, 2]), Err(InvalidJet));
        assert_eq!(run(&[jet], 0, &[], &[1, 2, 3]), Ok(nb(0, 0, 103, 1)));

        let nodes = [unit, injl, raw(16, 0, 0, 0, 0, 0)];
        let mut out = [ZERO_BOUNDS; 3];
        for (tl, nl, ol) in [(5, 2, 3), (4, 4, 3), (4, 3, 2)] {
            assert_eq!(
                compute_bounds_into(&tys, tl, &nodes, nl, &[], &mut out[..ol]),
                Err(OutOfBounds)
            );
        }
        assert_eq!(out, [ZERO_BOUNDS; 3]);
        assert_eq!(
            compute_bounds_into(&tys, 4, &nodes, 2, &[], &mut out),
            Ok(())
        );
        assert_eq!(out[..2], [leaf, nb(0, 0, 200, 1)]);
        assert_eq!(
            compute_bounds_into(&tys, 4, &nodes, 3, &[], &mut out),
            Err(InvalidOp)
        );
        assert_eq!(compute_bounds_into(&tys, 0, &[], 0, &[], &mut []), Ok(()));
    }
}
