//! Static resource bounds for [`crate::bit_machine::exec_into`].
//!
//! [`compute_bounds_into`] visits nodes in topological order, so [`node_bounds_step`] can reuse each child's bounds.
//! Use [`total_cells`] and [`total_frames`] at the root to size the cell and frame buffers.
//! The call stack needs `max_stack` slots, including the node's own `Goto` entry.
//! Here `s` and `t` stand for the children's stack bounds.
//!
//! | Combinator | `max_stack` |
//! |---|---|
//! | `iden`, `unit`, `witness`, `fail`, `word`, `jet` | `1` |
//! | `injl t`, `injr t`, `take t` | `t` |
//! | `drop t`, `assertl t _`, `assertr _ t` | `1 + t` |
//! | `case s t` | `1 + max(s, t)` |
//! | `pair s t` | `max(1 + s, t)` |
//! | `comp s t` | `max(3 + s, 1 + t)` |
//! | `disconnect s t` | `max(5 + s, 2 + t)` |
//!
//! # Arithmetic
//!
//! Cell, frame and cost recurrences follow `rust-simplicity` and `Spec/StaticAnalysis.lean`.
//! Space calculations check each addition and report [`AnalysisError::Overflow`] if the result exceeds `u32::MAX`.
//! Bit widths already fit in `u32` and costs saturate at `u32::MAX`.
//!
//! Track A verifies the traversal.
//! Track B also verifies the linked [`is_consensus_cost_valid`], [`total_frames`] and [`total_cells`] functions.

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
    /// A type index is not below `ty_len`, a type has an invalid tag, or a `disconnect` target is not a product.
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

/// Read a type from the live prefix.
/// An oversized prefix gives `OutOfBounds` and a bad index or tag gives `InvalidType`.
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

/// Look up child `c` and its bounds, rejecting `c >= i` as `InvalidChild`.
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

/// Injections and `take` reuse the child's stack bound.
/// A `drop` or assertion adds one pending step.
fn unary(t: NodeBounds, stack: u32) -> Result<NodeBounds, AnalysisError> {
    let max_stack = checked!(max_stack: add(stack, t.max_stack));

    Ok(NodeBounds {
        extra_cells: t.extra_cells,
        extra_frames: t.extra_frames,
        cost: cost1(t.cost),
        max_stack,
    })
}

/// Bounds of `comp s t` with intermediate type width `mid`.
fn comp(s: NodeBounds, t: NodeBounds, mid: u32) -> Result<NodeBounds, AnalysisError> {
    let extra_cells = checked!(v: add(mid, max(s.extra_cells, t.extra_cells)));
    let extra_frames = checked!(v: add(1, max(s.extra_frames, t.extra_frames)));
    let ls = checked!(v: add(3, s.max_stack));
    let rs = checked!(v: add(1, t.max_stack));

    Ok(NodeBounds {
        extra_cells,
        extra_frames,
        cost: cost3(mid, s.cost, t.cost),
        max_stack: max(ls, rs),
    })
}

/// Bounds of `case s t`.
fn case(s: NodeBounds, t: NodeBounds) -> Result<NodeBounds, AnalysisError> {
    let max_stack = checked!(max_stack: add(1, max(s.max_stack, t.max_stack)));

    Ok(NodeBounds {
        extra_cells: max(s.extra_cells, t.extra_cells),
        extra_frames: max(s.extra_frames, t.extra_frames),
        cost: cost1(max(s.cost, t.cost)),
        max_stack,
    })
}

/// Bounds of `pair s t`.
fn pair(s: NodeBounds, t: NodeBounds) -> Result<NodeBounds, AnalysisError> {
    let ls = checked!(ls: add(1, s.max_stack));

    Ok(NodeBounds {
        extra_cells: max(s.extra_cells, t.extra_cells),
        extra_frames: max(s.extra_frames, t.extra_frames),
        cost: cost2(s.cost, t.cost),
        max_stack: max(ls, t.max_stack),
    })
}

/// Account for both temporary frames of `disconnect s t`.
/// The left child reads `src = |2^256 × A|` cells, writes `tgt = |B × C|` cells and leaves `b = |B|` cells for the output.
fn disconnect(
    s: NodeBounds,
    t: NodeBounds,
    src: u32,
    tgt: u32,
    b: u32,
) -> Result<NodeBounds, AnalysisError> {
    let io = checked!(v: add(src, tgt));
    let extra_cells = checked!(v: add(io, max(s.extra_cells, t.extra_cells)));
    let extra_frames = checked!(v: add(2, max(s.extra_frames, t.extra_frames)));
    let ls = checked!(v: add(5, s.max_stack));
    let rs = checked!(v: add(2, t.max_stack));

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

/// Compute bounds for node `i` using earlier rows `bounds[c]` and the selected profile's `jet_costs`.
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
    match_tag! { node.op;
        OP_IDEN => {
            let w = checked!(w: ty_width(tys, ty_len, node.src_ty));
            Ok(leaf(0, cost1(w)))
        },
        OP_UNIT => Ok(leaf(0, COST_OVERHEAD)),
        OP_INJL | OP_INJR | OP_TAKE => {
            let (_, t) = checked!(p: child(nodes, bounds, i, node.left));
            unary(t, 0)
        },
        OP_DROP | OP_ASSERTL => {
            let (_, t) = checked!(p: child(nodes, bounds, i, node.left));
            unary(t, 1)
        },
        OP_ASSERTR => {
            let (_, t) = checked!(p: child(nodes, bounds, i, node.right));
            unary(t, 1)
        },
        OP_COMP | OP_CASE | OP_PAIR | OP_DISCONNECT => {
            let (ls, s) = checked!(c: child(nodes, bounds, i, node.left));
            let (_, t) = checked!(c: child(nodes, bounds, i, node.right));

            match_tag! { node.op;
                OP_COMP => {
                    let mid = checked!(mid: ty_width(tys, ty_len, ls.tgt_ty));
                    comp(s, t, mid)
                },
                OP_CASE => case(s, t),
                OP_PAIR => pair(s, t),
                _ => {
                    let src = checked!(w: ty_width(tys, ty_len, ls.src_ty));
                    let tgt = checked!(e: ty_entry(tys, ty_len, ls.tgt_ty));
                    if tgt.tag != TY_PROD {
                        return Err(AnalysisError::InvalidType);
                    }

                    let b = checked!(b: ty_width(tys, ty_len, tgt.left));
                    disconnect(s, t, src, tgt.bit_width, b)
                }
            }
        },
        OP_WITNESS => {
            let w = checked!(w: ty_width(tys, ty_len, node.tgt_ty));
            Ok(leaf(w, cost1(w)))
        },
        OP_FAIL => Ok(leaf(0, 0)),
        OP_WORD => {
            let w = checked!(w: ty_width(tys, ty_len, node.tgt_ty));
            Ok(leaf(0, cost1(w)))
        },
        OP_JET => {
            let j = node.aux0 as usize;
            if j >= jet_costs.len() {
                return Err(AnalysisError::InvalidJet);
            }

            Ok(leaf(0, cost1(jet_costs[j])))
        },
        _ => Err(AnalysisError::InvalidOp),
    }
}

/// Fill `bounds[..node_len]` in node order using [`node_bounds_step`].
/// An error may leave a partially written prefix.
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

/// A root with arrow `A ⊢ B` requires `|A| + |B| + b.extra_cells` cells.
pub fn total_cells(
    tys: &[TyEntry],
    ty_len: usize,
    node: Node,
    b: NodeBounds,
) -> Result<u32, AnalysisError> {
    let src = checked!(w: ty_width(tys, ty_len, node.src_ty));
    let tgt = checked!(w: ty_width(tys, ty_len, node.tgt_ty));

    match add(src, tgt) {
        Ok(io) => add(io, b.extra_cells),
        Err(e) => Err(e),
    }
}

/// A root needs `IO_EXTRA_FRAMES + b.extra_frames` live frames.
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
    use super::{AnalysisError::*, *};
    use crate::test_arena::{Arena, ZERO_BOUNDS, raw, ty};
    use crate::types::{TY_SUM, TY_UNIT};

    const WIDE_TYPES: [TyEntry; 4] = [
        ty(TY_UNIT, 0, 0, 0),
        ty(TY_SUM, 0, 0, 1),
        ty(TY_PROD, 0, 0, u32::MAX - 1),
        ty(TY_PROD, 1, 0, u32::MAX),
    ];
    const NEAR_MAX_COST: NodeBounds = expected(0, 0, u32::MAX - 10, 1);
    const TYPES: [TyEntry; 4] = [
        ty(TY_UNIT, 0, 0, 0),
        ty(TY_SUM, 0, 0, 1),
        ty(3, 0, 0, 0),
        ty(TY_SUM, 0, 1, 2),
    ];
    const UNIT: Node = raw(OP_UNIT, 0, 0, 0, 0);
    const INJL: Node = raw(OP_INJL, 0, 0, 0, 1);
    const LEAF: NodeBounds = expected(0, 0, 100, 1);

    const fn expected(
        extra_cells: u32,
        extra_frames: u32,
        cost: u32,
        max_stack: u32,
    ) -> NodeBounds {
        NodeBounds {
            extra_cells,
            extra_frames,
            cost,
            max_stack,
        }
    }

    #[test]
    fn bounds_and_error_layout() {
        assert_eq!(core::mem::size_of::<NodeBounds>(), 16);
        assert_eq!(core::mem::align_of::<NodeBounds>(), 4);
        assert_eq!(core::mem::size_of::<AnalysisError>(), 1);
    }

    #[test]
    fn consensus_cost_limit_is_inclusive() {
        assert!(is_consensus_cost_valid(0));
        assert!(is_consensus_cost_valid(CONSENSUS_MAX_COST));
        assert!(!is_consensus_cost_valid(CONSENSUS_MAX_COST + 1));
        assert!(!is_consensus_cost_valid(u32::MAX));
    }

    #[test]
    fn combinator_bounds_match_the_typed_arena() {
        let mut a = Arena::new();
        let (one, w2, w3, w5) = (a.one, a.word(2), a.word(3), a.word(5));
        let (s32, p32, s12) = (a.sum(w3, w2), a.prod(w3, w2), a.sum(one, w2));
        let (case_ty, p13) = (a.prod(s12, w3), a.prod(one, w3));
        let (p23, p3u) = (a.prod(w2, w3), a.prod(w3, one));

        let (iden3, iden2, unit3) = (a.iden(w3), a.iden(w2), a.unit(w3));
        let (injl, injr) = (a.injl(iden3, s32), a.injr(iden2, s32));
        let (take, drop) = (a.take(iden3, p32), a.drop(iden2, p32));
        let word3 = a.const_word(w3, 3, 0);
        let comp = a.comp(word3, iden3);
        let left = a.drop(iden3, p13);
        let comp33 = a.comp(iden3, iden3);
        let right = a.drop(comp33, p23);

        let expected = [
            (iden3, expected(0, 0, 108, 1)),
            (iden2, expected(0, 0, 104, 1)),
            (unit3, expected(0, 0, 100, 1)),
            (injl, expected(0, 0, 208, 1)),
            (injr, expected(0, 0, 204, 1)),
            (take, expected(0, 0, 208, 1)),
            (drop, expected(0, 0, 204, 2)),
            (word3, expected(0, 0, 108, 1)),
            (comp, expected(8, 1, 324, 4)),
            (left, expected(0, 0, 208, 2)),
            (comp33, expected(8, 1, 324, 4)),
            (right, expected(8, 1, 424, 5)),
            (a.case(left, right, case_ty), expected(8, 1, 524, 6)),
            (a.assertl(left, case_ty), expected(0, 0, 308, 3)),
            (a.assertr(right, case_ty), expected(8, 1, 524, 6)),
            (a.pair(iden3, unit3, p3u), expected(0, 0, 308, 2)),
            (a.witness(one, w5, 0, 32), expected(32, 0, 132, 1)),
            (a.fail(one, w5), expected(0, 0, 0, 1)),
            (a.const_word(w5, 5, 0), expected(0, 0, 132, 1)),
            (a.jet(w5, w3, 1), expected(0, 0, 5100, 1)),
        ];

        let bounds = a.bounds(&[7, 5000]);

        assert_eq!(a.node_len, bounds.len());
        for (i, want) in expected {
            assert_eq!(bounds[i as usize], want, "node {i}");
        }

        let b = bounds[comp as usize];
        assert_eq!(total_cells(&a.tys, a.ty_len, a.node(comp), b), Ok(16));
        assert_eq!(total_frames(b), Ok(3));
    }

    #[test]
    fn disconnect_accounts_for_both_intermediate_frames() {
        let mut a = Arena::new();
        let (one, w8) = (a.one, a.word(8));
        let (two, t_ty) = (a.sum(one, one), a.prod(w8, one));

        let iden = a.iden(w8);
        let (take, unit) = (a.take(iden, t_ty), a.unit(t_ty));
        let (s, u1) = (a.pair(take, unit, t_ty), a.unit(one));
        let (t, bd) = (a.injl(u1, two), a.prod(w8, two));
        let d = a.disconnect(s, t, bd);

        let bounds = a.bounds(&[]);

        assert_eq!(bounds[s as usize], expected(0, 0, 656, 2));
        assert_eq!(bounds[t as usize], expected(0, 0, 200, 1));

        let b = bounds[d as usize];
        assert_eq!(b, expected(512, 2, 1980, 7));
        assert_eq!(total_cells(&a.tys, a.ty_len, a.node(d), b), Ok(769));
        assert_eq!(total_frames(b), Ok(4));
    }

    #[test]
    fn case_uses_the_more_expensive_branch() {
        let mut a = Arena::new();
        let one = a.one;
        let two = a.sum(one, one);
        let (w3, p11, pc) = (a.word(3), a.prod(one, one), a.prod(two, one));

        let w = a.witness(one, w3, 0, 8);
        let (left, fail) = (a.drop(w, p11), a.fail(p11, w3));
        let case = a.case(left, fail, pc);

        let bounds = a.bounds(&[]);

        assert_eq!(bounds[w as usize], expected(8, 0, 108, 1));
        assert_eq!(bounds[fail as usize], expected(0, 0, 0, 1));
        assert_eq!(bounds[case as usize], expected(8, 0, 308, 3));
    }

    #[test]
    fn composition_charges_each_use_of_a_shared_node() {
        let mut a = Arena::new();
        let id = a.iden(a.one);
        let twice = a.comp(id, id);
        let four = a.comp(twice, twice);
        let six = a.comp(four, twice);

        let bounds = a.bounds(&[]);

        assert_eq!(bounds[twice as usize], expected(0, 1, 300, 4));
        assert_eq!(bounds[four as usize], expected(0, 2, 700, 7));
        assert_eq!(bounds[six as usize], expected(0, 3, 1100, 10));
    }

    #[test]
    fn composition_saturates_cost_before_cell_overflow() {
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
    }

    #[test]
    fn node_steps_check_space_and_saturate_cost() {
        let tys = &WIDE_TYPES;
        let step = |op, src, tgt, child| {
            let nodes = [raw(OP_IDEN, 0, 0, src, tgt), raw(op, 0, 0, src, tgt)];
            node_bounds_step(tys, tys.len(), &nodes, &[child], 1, &[])
        };
        let max_cells = expected(u32::MAX, 0, 0, 1);
        let max_stack = expected(0, 0, 0, u32::MAX);

        for (op, src, tgt, ch) in [
            (OP_COMP, 0, 1, max_cells),
            (OP_COMP, 0, 0, expected(0, u32::MAX, 0, 1)),
            (OP_COMP, 0, 0, expected(0, 0, 0, u32::MAX - 2)),
            (OP_CASE, 0, 0, max_stack),
            (OP_PAIR, 0, 0, max_stack),
            (OP_DROP, 0, 0, max_stack),
            (OP_ASSERTL, 0, 0, max_stack),
            (OP_DISCONNECT, 1, 3, expected(0, 0, 0, 1)),
        ] {
            assert_eq!(step(op, src, tgt, ch), Err(Overflow), "op {op}");
        }

        let cells = step(OP_COMP, 0, 0, max_cells).map(|b| b.extra_cells);
        assert_eq!(cells, Ok(u32::MAX));
        let stack = step(OP_TAKE, 0, 0, max_stack).map(|b| b.max_stack);
        assert_eq!(stack, Ok(u32::MAX));

        for r in [
            step(OP_INJL, 0, 0, NEAR_MAX_COST),
            step(OP_PAIR, 0, 0, NEAR_MAX_COST),
            step(OP_IDEN, 2, 2, expected(0, 0, 0, 1)),
        ] {
            assert_eq!(r.map(|b| b.cost), Ok(u32::MAX));
        }

        let jet = [raw(OP_JET, 0, 0, 0, 0)];
        let bounds = node_bounds_step(tys, 4, &jet, &[], 0, &[u32::MAX]);
        assert_eq!(bounds, Ok(expected(0, 0, u32::MAX, 1)));
    }

    #[test]
    fn disconnect_checks_space_and_saturates_cost() {
        let step = |child| {
            let nodes = [raw(OP_IDEN, 0, 0, 1, 1), raw(OP_DISCONNECT, 0, 0, 0, 0)];
            let dtys = [ty(TY_UNIT, 0, 0, 0), ty(TY_PROD, 0, 0, 2)];
            node_bounds_step(&dtys, 2, &nodes, &[child], 1, &[])
        };

        assert_eq!(step(expected(0, 0, 0, 1)), Ok(expected(4, 2, 106, 6)));

        let exact = step(expected(u32::MAX - 4, 0, 0, 1));
        assert_eq!(exact.map(|b| b.extra_cells), Ok(u32::MAX));

        for ch in [
            expected(u32::MAX - 3, 0, 0, 1),
            expected(0, u32::MAX - 1, 0, 1),
            expected(0, 0, 0, u32::MAX - 4),
        ] {
            assert_eq!(step(ch), Err(Overflow));
        }

        assert_eq!(step(NEAR_MAX_COST).map(|b| b.cost), Ok(u32::MAX));
    }

    #[test]
    fn total_cells_and_frames_allow_exactly_u32_max() {
        let tys = &WIDE_TYPES;
        let cells = |src, extra| {
            let node = raw(OP_IDEN, 0, 0, src, 1);
            total_cells(tys, 4, node, expected(extra, 0, 0, 1))
        };

        assert_eq!(cells(2, 0), Ok(u32::MAX));
        assert_eq!(cells(2, 1), Err(Overflow));
        assert_eq!(cells(3, 0), Err(Overflow));

        assert_eq!(total_frames(expected(0, u32::MAX - 2, 0, 1)), Ok(u32::MAX));
        assert_eq!(total_frames(expected(0, u32::MAX - 1, 0, 1)), Err(Overflow));
    }

    #[test]
    fn step_checks_node_type_and_child_slice_lengths() {
        let nodes = [UNIT, INJL];
        let id = [raw(OP_IDEN, 0, 0, 0, 0)];
        let short = Err(OutOfBounds);

        assert_eq!(node_bounds_step(&TYPES, 4, &[UNIT], &[], 1, &[]), short);
        assert_eq!(node_bounds_step(&TYPES, 5, &id, &[], 0, &[]), short);
        assert_eq!(node_bounds_step(&TYPES, 4, &nodes, &[], 1, &[]), short);

        let bounds = node_bounds_step(&TYPES, 4, &nodes, &[LEAF], 1, &[]);
        assert_eq!(bounds, Ok(expected(0, 0, 200, 1)));
    }

    #[test]
    fn step_rejects_missing_or_malformed_types() {
        for n in [
            raw(OP_IDEN, 0, 0, 4, 4),
            raw(OP_IDEN, 0, 0, 2, 2),
            raw(OP_WITNESS, 0, 0, 0, 9),
            raw(OP_WORD, 0, 0, 0, 2),
        ] {
            let result = node_bounds_step(&TYPES, 4, &[n], &[], 0, &[]);
            assert_eq!(result, Err(InvalidType));
        }

        for (op, child) in [
            (OP_DISCONNECT, raw(OP_IDEN, 0, 0, 1, 1)),
            (OP_COMP, raw(OP_IDEN, 0, 0, 0, 7)),
        ] {
            let nodes = [child, raw(op, 0, 0, 0, 0)];
            let result = node_bounds_step(&TYPES, 4, &nodes, &[LEAF], 1, &[]);
            assert_eq!(result, Err(InvalidType));
        }
    }

    #[test]
    fn child_indices_must_precede_their_parent() {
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
            let nodes = [UNIT, raw(op, l, r, 0, 0)];
            let result = node_bounds_step(&TYPES, 4, &nodes, &[LEAF, LEAF], 1, &[]);
            assert_eq!(result, Err(InvalidChild), "op {op}");
        }
    }

    #[test]
    fn step_distinguishes_unknown_operations_from_missing_jet_costs() {
        let run = |node, costs: &[u32]| node_bounds_step(&TYPES, 4, &[node], &[], 0, costs);

        for op in [16, 17, u32::MAX] {
            assert_eq!(run(raw(op, 0, 0, 0, 0), &[]), Err(InvalidOp));
        }

        let jet = Node {
            aux0: 2,
            ..raw(OP_JET, 0, 0, 0, 0)
        };
        assert_eq!(run(jet, &[1, 2]), Err(InvalidJet));
        assert_eq!(run(jet, &[1, 2, 3]), Ok(expected(0, 0, 103, 1)));
    }

    #[test]
    fn arena_checks_lengths_before_writing_the_requested_prefix() {
        let nodes = [UNIT, INJL, raw(16, 0, 0, 0, 0)];
        let compute = |types, count, out: &mut [NodeBounds]| {
            compute_bounds_into(&TYPES, types, &nodes, count, &[], out)
        };
        let mut out = [ZERO_BOUNDS; 3];

        for (types, count, space) in [(5, 2, 3), (4, 4, 3), (4, 3, 2)] {
            assert_eq!(compute(types, count, &mut out[..space]), Err(OutOfBounds));
        }
        assert_eq!(out, [ZERO_BOUNDS; 3]);

        assert_eq!(compute(4, 2, &mut out), Ok(()));
        assert_eq!(out[..2], [LEAF, expected(0, 0, 200, 1)]);

        assert_eq!(compute(4, 3, &mut out), Err(InvalidOp));
        assert_eq!(compute_bounds_into(&TYPES, 0, &[], 0, &[], &mut []), Ok(()));
    }
}
