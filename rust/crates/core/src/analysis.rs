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
//! Every function is written for Hax/Charon/Aeneas extraction and binary-level
//! verification: every slice index is guarded immediately before access, and
//! there are no iterators, closures, recursion, `?`, `unwrap`, or heap
//! allocation.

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
    use crate::test_arena::Arena;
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

    #[test]
    fn layout_and_constants() {
        assert_eq!(core::mem::size_of::<NodeBounds>(), 16);
        assert_eq!(core::mem::align_of::<NodeBounds>(), 4);
        assert_eq!(core::mem::size_of::<AnalysisError>(), 1);
        assert!(is_consensus_cost_valid(0));
        assert!(is_consensus_cost_valid(CONSENSUS_MAX_COST));
        assert!(!is_consensus_cost_valid(CONSENSUS_MAX_COST + 1));
        assert!(!is_consensus_cost_valid(u32::MAX));
    }

    /// One node of each of the 16 combinators, against the recurrences of
    /// `rust-simplicity/src/analysis.rs` (plus `max_stack`).
    #[test]
    fn every_combinator() {
        let mut a = Arena::new();
        let one = a.one;
        let w2 = a.word(2);
        let w3 = a.word(3);
        let w5 = a.word(5);
        let s32 = a.sum(w3, w2);
        let p32 = a.prod(w3, w2);
        let s12 = a.sum(one, w2);
        let case_ty = a.prod(s12, w3);
        let p13 = a.prod(one, w3);
        let p23 = a.prod(w2, w3);
        let p3u = a.prod(w3, one);

        let iden3 = a.iden(w3);
        let iden2 = a.iden(w2);
        let unit3 = a.unit(w3);
        let injl = a.injl(iden3, s32);
        let injr = a.injr(iden2, s32);
        let take = a.take(iden3, p32);
        let drop = a.drop(iden2, p32);
        let word3 = a.const_word(w3, 3, 0);
        let comp = a.comp(word3, iden3);
        let s = a.drop(iden3, p13);
        let comp33 = a.comp(iden3, iden3);
        let t = a.drop(comp33, p23);
        let case = a.case(s, t, case_ty);
        let assertl = a.assertl(s, case_ty);
        let assertr = a.assertr(t, case_ty);
        let pair = a.pair(iden3, unit3, p3u);
        let witness = a.witness(one, w5, 0, 32);
        let fail = a.fail(one, w5);
        let word5 = a.const_word(w5, 5, 0);
        let jet = a.jet(w5, w3, 1);
        let b = a.bounds(&[7, 5000]);

        let want = [
            ("iden 2^8", iden3, nb(0, 0, 108, 1)),
            ("iden 2^4", iden2, nb(0, 0, 104, 1)),
            ("unit", unit3, nb(0, 0, 100, 1)),
            ("injl", injl, nb(0, 0, 208, 1)),
            ("injr", injr, nb(0, 0, 204, 1)),
            ("take", take, nb(0, 0, 208, 1)),
            ("drop", drop, nb(0, 0, 204, 2)),
            ("word 2^8", word3, nb(0, 0, 108, 1)),
            ("comp word iden", comp, nb(8, 1, 324, 4)),
            ("drop iden", s, nb(0, 0, 208, 2)),
            ("comp iden iden", comp33, nb(8, 1, 324, 4)),
            ("drop comp", t, nb(8, 1, 424, 5)),
            ("case", case, nb(8, 1, 524, 6)),
            ("assertl", assertl, nb(0, 0, 308, 3)),
            ("assertr", assertr, nb(8, 1, 524, 6)),
            ("pair", pair, nb(0, 0, 308, 2)),
            ("witness 2^32", witness, nb(32, 0, 132, 1)),
            ("fail", fail, nb(0, 0, 0, 1)),
            ("word 2^32", word5, nb(0, 0, 132, 1)),
            ("jet", jet, nb(0, 0, 5100, 1)),
        ];
        for (name, i, want) in want {
            assert_eq!(b[i as usize], want, "{name}");
        }
        assert_eq!(a.node_len, b.len());
    }

    /// The `decide +kernel` checks at the end of `Spec/StaticAnalysis.lean`.
    #[test]
    fn spec_sanity_vectors() {
        // `comp (word 3 0xa5) iden : 1 ⊢ 2^8`.
        let mut a = Arena::new();
        let w3 = a.word(3);
        let word = a.const_word(w3, 3, 0);
        let iden = a.iden(w3);
        let c = a.comp(word, iden);
        let b = a.bounds(&[])[c as usize];
        assert_eq!(b, nb(8, 1, 324, 4));
        assert_eq!(total_cells(&a.tys, a.ty_len, a.node(c), b), Ok(16));
        assert_eq!(total_frames(b), Ok(3));

        // `disconnect (pair (take iden) unit) (injl unit) : 1 ⊢ 2^256 × 2`.
        let mut a = Arena::new();
        let one = a.one;
        let w8 = a.word(8);
        let two = a.sum(one, one);
        let t_ty = a.prod(w8, one);
        let iden = a.iden(w8);
        let take = a.take(iden, t_ty);
        let unit = a.unit(t_ty);
        let s = a.pair(take, unit, t_ty);
        let unit1 = a.unit(one);
        let t = a.injl(unit1, two);
        let bd = a.prod(w8, two);
        let d = a.disconnect(s, t, bd);
        let all = a.bounds(&[]);
        assert_eq!(all[s as usize], nb(0, 0, 656, 2));
        assert_eq!(all[t as usize], nb(0, 0, 200, 1));
        let b = all[d as usize];
        assert_eq!(b, nb(512, 2, 1980, 7));
        assert_eq!(total_cells(&a.tys, a.ty_len, a.node(d), b), Ok(769));
        assert_eq!(total_frames(b), Ok(4));

        // `case (drop (witness 0x5a)) (fail 0 0) : (2 × 1) ⊢ 2^8`.
        let mut a = Arena::new();
        let one = a.one;
        let w3 = a.word(3);
        let two = a.sum(one, one);
        let p11 = a.prod(one, one);
        let pc = a.prod(two, one);
        let w = a.witness(one, w3, 0, 8);
        let dw = a.drop(w, p11);
        let f = a.fail(p11, w3);
        let c = a.case(dw, f, pc);
        let all = a.bounds(&[]);
        assert_eq!(all[w as usize], nb(8, 0, 108, 1));
        assert_eq!(all[f as usize], nb(0, 0, 0, 1));
        assert_eq!(all[c as usize], nb(8, 0, 308, 3));
    }

    /// `shared_grandchild` of `rust-simplicity/src/node/redeem.rs`.
    #[test]
    fn shared_grandchild() {
        let mut a = Arena::new();
        let one = a.one;
        let id1 = a.iden(one);
        let cp2 = a.comp(id1, id1);
        let cp3 = a.comp(cp2, cp2);
        let main = a.comp(cp3, cp2);
        let b = a.bounds(&[]);
        assert_eq!(b[cp2 as usize], nb(0, 1, 300, 4));
        assert_eq!(b[cp3 as usize], nb(0, 2, 700, 7));
        assert_eq!(b[main as usize], nb(0, 3, 1100, 10));
    }

    /// Checked bounds fail with `Overflow` where `rust-simplicity` adds
    /// unchecked `usize`s; costs saturate.
    #[test]
    fn overflow_is_rejected() {
        // A well-typed program: `extra_cells` of `comp^4 (iden 2^(2^30))` is
        // 4 * 2^30 = 2^32.
        let mut a = Arena::new();
        let w30 = a.word(30);
        let mut c = a.iden(w30);
        for _ in 0..3 {
            c = a.comp(c, c);
        }
        let ok = a.bounds(&[])[c as usize];
        assert_eq!(ok.extra_cells, 3 << 30);
        assert_eq!(ok.cost, u32::MAX, "cost saturates");
        let top = a.comp(c, c);
        let mut out = vec![nb(0, 0, 0, 0); a.node_len];
        assert_eq!(
            compute_bounds_into(&a.tys, a.ty_len, &a.nodes, a.node_len, &[], &mut out),
            Err(AnalysisError::Overflow)
        );
        assert_eq!(out[c as usize], ok, "earlier bounds are written");
        assert_eq!(top as usize, a.node_len - 1);
        assert_eq!(
            total_cells(&a.tys, a.ty_len, a.node(c), ok),
            Err(AnalysisError::Overflow),
            "2^30 + 2^30 + 3 * 2^30"
        );

        // Raw arenas: child bounds near `u32::MAX`.
        let tys = [
            ty(TY_UNIT, 0, 0, 0),
            ty(TY_SUM, 0, 0, 1),
            ty(TY_PROD, 0, 0, u32::MAX - 1),
            ty(TY_PROD, 1, 0, u32::MAX),
        ];
        let step = |op: u32, src: u32, tgt: u32, child: NodeBounds| {
            let nodes = [raw(OP_IDEN, 0, 0, src, tgt, 0), raw(op, 0, 0, src, tgt, 0)];
            node_bounds_step(&tys, tys.len(), &nodes, &[child], 1, &[])
        };
        let big = |f: fn(&mut NodeBounds)| {
            let mut b = nb(0, 0, 0, 1);
            f(&mut b);
            b
        };
        let of = Err(AnalysisError::Overflow);
        let cells_max = big(|b| b.extra_cells = u32::MAX);
        let frames_max = big(|b| b.extra_frames = u32::MAX);
        let stack_max = big(|b| b.max_stack = u32::MAX);
        let stack_m2 = big(|b| b.max_stack = u32::MAX - 2);
        let cost_max = big(|b| b.cost = u32::MAX - 10);
        // `comp`: `mid + max(cells)`, `1 + max(frames)`, `3 + stack`.
        assert_eq!(step(OP_COMP, 0, 1, cells_max), of);
        assert_eq!(
            step(OP_COMP, 0, 0, cells_max).map(|b| b.extra_cells),
            Ok(u32::MAX)
        );
        assert_eq!(step(OP_COMP, 0, 0, frames_max), of);
        assert_eq!(step(OP_COMP, 0, 0, stack_m2), of);
        // `case`, `pair`, `drop`, `assertl`: `1 + stack`.
        assert_eq!(step(OP_CASE, 0, 0, stack_max), of);
        assert_eq!(step(OP_PAIR, 0, 0, stack_max), of);
        assert_eq!(step(OP_DROP, 0, 0, stack_max), of);
        assert_eq!(step(OP_ASSERTL, 0, 0, stack_max), of);
        // `injl`, `injr`, `take` add no stack and keep cells and frames.
        assert_eq!(
            step(OP_TAKE, 0, 0, stack_max).map(|b| b.max_stack),
            Ok(u32::MAX)
        );
        // `disconnect`: `src + tgt + max(cells)`, `2 + max(frames)`,
        // `5 + stack`. Left child `src_ty = 1`, `tgt_ty = 3 = 2 × 1`.
        assert_eq!(step(OP_DISCONNECT, 1, 3, nb(0, 0, 0, 1)), of);
        let d = |child| {
            let nodes = [
                raw(OP_IDEN, 0, 0, 1, 1, 0),
                raw(OP_DISCONNECT, 0, 0, 0, 0, 0),
            ];
            let tys = [ty(TY_UNIT, 0, 0, 0), ty(TY_PROD, 0, 0, 2)];
            node_bounds_step(&tys, tys.len(), &nodes, &[child], 1, &[])
        };
        assert_eq!(
            d(nb(0, 0, 0, 1)),
            Ok(nb(4, 2, 106, 6)),
            "100 + 2 + 2 + 2 + |1|"
        );
        assert_eq!(
            d(big(|b| b.extra_cells = u32::MAX - 4)).map(|b| b.extra_cells),
            Ok(u32::MAX)
        );
        assert_eq!(d(big(|b| b.extra_cells = u32::MAX - 3)), of);
        assert_eq!(d(big(|b| b.extra_frames = u32::MAX - 1)), of);
        assert_eq!(d(big(|b| b.max_stack = u32::MAX - 4)), of);
        // Costs saturate instead of failing.
        assert_eq!(step(OP_INJL, 0, 0, cost_max).map(|b| b.cost), Ok(u32::MAX));
        assert_eq!(step(OP_PAIR, 0, 0, cost_max).map(|b| b.cost), Ok(u32::MAX));
        assert_eq!(
            step(OP_IDEN, 2, 2, nb(0, 0, 0, 1)).map(|b| b.cost),
            Ok(u32::MAX)
        );
        assert_eq!(d(cost_max).map(|b| b.cost), Ok(u32::MAX));
        let nodes = [raw(OP_JET, 0, 0, 0, 0, 0)];
        assert_eq!(
            node_bounds_step(&tys, tys.len(), &nodes, &[], 0, &[u32::MAX]),
            Ok(nb(0, 0, u32::MAX, 1))
        );

        // Totals.
        let of = Err(AnalysisError::Overflow);
        let node = raw(OP_IDEN, 0, 0, 2, 1, 0);
        assert_eq!(
            total_cells(&tys, tys.len(), node, nb(0, 0, 0, 1)),
            Ok(u32::MAX)
        );
        assert_eq!(total_cells(&tys, tys.len(), node, nb(1, 0, 0, 1)), of);
        let node = raw(OP_IDEN, 0, 0, 3, 1, 0);
        assert_eq!(total_cells(&tys, tys.len(), node, nb(0, 0, 0, 1)), of);
        assert_eq!(total_frames(nb(0, u32::MAX - 2, 0, 1)), Ok(u32::MAX));
        assert_eq!(total_frames(nb(0, u32::MAX - 1, 0, 1)), of);
    }

    #[test]
    fn error_paths() {
        let tys = [
            ty(TY_UNIT, 0, 0, 0),
            ty(TY_SUM, 0, 0, 1),
            ty(3, 0, 0, 0),
            ty(TY_SUM, 0, 1, 2),
        ];
        let leaf = nb(0, 0, 100, 1);
        let step = |nodes: &[Node], i: usize, bounds: &[NodeBounds], jets: &[u32]| {
            node_bounds_step(&tys, tys.len(), nodes, bounds, i, jets)
        };
        let unit = raw(OP_UNIT, 0, 0, 0, 0, 0);

        // OutOfBounds: node index past `nodes`, `ty_len` past `tys`, a child
        // without bounds.
        assert_eq!(step(&[unit], 1, &[], &[]), Err(AnalysisError::OutOfBounds));
        let iden = raw(OP_IDEN, 0, 0, 0, 0, 0);
        assert_eq!(
            node_bounds_step(&tys, tys.len() + 1, &[iden], &[], 0, &[]),
            Err(AnalysisError::OutOfBounds)
        );
        let injl = raw(OP_INJL, 0, 0, 0, 1, 0);
        assert_eq!(
            step(&[unit, injl], 1, &[], &[]),
            Err(AnalysisError::OutOfBounds)
        );
        assert_eq!(step(&[unit, injl], 1, &[leaf], &[]), Ok(nb(0, 0, 200, 1)));

        // InvalidType: type index past `ty_len`, invalid tag, `disconnect`
        // whose left child's target is not a product.
        let iden = raw(OP_IDEN, 0, 0, 4, 4, 0);
        assert_eq!(step(&[iden], 0, &[], &[]), Err(AnalysisError::InvalidType));
        let iden = raw(OP_IDEN, 0, 0, 2, 2, 0);
        assert_eq!(step(&[iden], 0, &[], &[]), Err(AnalysisError::InvalidType));
        let witness = raw(OP_WITNESS, 0, 0, 0, 9, 0);
        assert_eq!(
            step(&[witness], 0, &[], &[]),
            Err(AnalysisError::InvalidType)
        );
        let word = raw(OP_WORD, 0, 0, 0, 2, 0);
        assert_eq!(step(&[word], 0, &[], &[]), Err(AnalysisError::InvalidType));
        let disc = raw(OP_DISCONNECT, 0, 0, 0, 0, 0);
        let s = raw(OP_IDEN, 0, 0, 1, 1, 0);
        assert_eq!(
            step(&[s, disc], 1, &[leaf], &[]),
            Err(AnalysisError::InvalidType)
        );
        let comp = raw(OP_COMP, 0, 0, 0, 0, 0);
        let s = raw(OP_IDEN, 0, 0, 0, 7, 0);
        assert_eq!(
            step(&[s, comp], 1, &[leaf], &[]),
            Err(AnalysisError::InvalidType)
        );

        // InvalidChild: a child that is not before the node.
        for (op, left, right) in [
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
            let n = raw(op, left, right, 0, 0, 0);
            assert_eq!(
                step(&[unit, n], 1, &[leaf, leaf], &[]),
                Err(AnalysisError::InvalidChild),
                "op {op}"
            );
        }

        // InvalidOp and InvalidJet.
        for op in [16, 17, u32::MAX] {
            let n = raw(op, 0, 0, 0, 0, 0);
            assert_eq!(step(&[n], 0, &[], &[]), Err(AnalysisError::InvalidOp));
        }
        let jet = raw(OP_JET, 0, 0, 0, 0, 2);
        assert_eq!(
            step(&[jet], 0, &[], &[1, 2]),
            Err(AnalysisError::InvalidJet)
        );
        assert_eq!(step(&[jet], 0, &[], &[1, 2, 3]), Ok(nb(0, 0, 103, 1)));

        // `compute_bounds_into` checks its lengths up front and stops at the
        // first error.
        let nodes = [unit, injl, raw(16, 0, 0, 0, 0, 0)];
        let mut out = [nb(0, 0, 0, 0); 3];
        let oob = Err(AnalysisError::OutOfBounds);
        assert_eq!(compute_bounds_into(&tys, 5, &nodes, 2, &[], &mut out), oob);
        assert_eq!(compute_bounds_into(&tys, 4, &nodes, 4, &[], &mut out), oob);
        assert_eq!(
            compute_bounds_into(&tys, 4, &nodes, 3, &[], &mut out[..2]),
            oob
        );
        assert_eq!(out, [nb(0, 0, 0, 0); 3]);
        assert_eq!(
            compute_bounds_into(&tys, 4, &nodes, 2, &[], &mut out),
            Ok(())
        );
        assert_eq!(out[..2], [leaf, nb(0, 0, 200, 1)]);
        assert_eq!(
            compute_bounds_into(&tys, 4, &nodes, 3, &[], &mut out),
            Err(AnalysisError::InvalidOp)
        );
        assert_eq!(compute_bounds_into(&tys, 0, &[], 0, &[], &mut []), Ok(()));
    }
}
