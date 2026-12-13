//! Consensus resource limits for a decoded DAG.
//! The `off` and `on` bounds correspond to the tail-call flag in `eval.c`.
//! Use [`crate::analysis`] to size the buffers for [`crate::bit_machine::exec_into`].

#![allow(clippy::question_mark, reason = "explicit matches for extraction")]

use crate::analysis::{COST_OVERHEAD, IO_EXTRA_FRAMES};
use crate::codec::Profile;
use crate::jets::bitcoin::{BITCOIN_JET_CMRS, BITCOIN_JET_COSTS};
use crate::jets::core::{CORE_JET_CMRS, CORE_JET_COSTS};
use crate::jets::elements::{ELEMENTS_JET_CMRS, ELEMENTS_JET_COSTS};
use crate::node::*;
use crate::types::{TY_PROD, TyEntry};

pub const CELLS_MAX: u32 = 5_242_880;
pub const BUDGET_MAX: u64 = 4_000_050;
pub const VISIT_EXEC: u8 = 1;
pub const VISIT_LEFT: u8 = 2;
pub const VISIT_RIGHT: u8 = 4;

#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub enum AdmissionError {
    Workspace,
    InvalidDag,
    InvalidWordSize,
    ExecMemory,
    ExecBudget,
    Overweight,
    AntiDos,
}

/// Extra space with the tail-call flag off and on, respectively.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub struct Extra {
    pub off: u32,
    pub on: u32,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub struct Bounds {
    pub cells: Extra,
    pub uwords: Extra,
    pub frames: Extra,
    pub cost: u32,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub struct Totals {
    pub cells: u32,
    pub uwords: u32,
    pub frames: u32,
    /// Milliweight units, including overhead.
    pub cost: u32,
}

const ZERO: Extra = Extra { off: 0, on: 0 };
/// Hidden children are absent from the live arena and contribute zero.
pub const HIDDEN_BOUNDS: Bounds = Bounds {
    cells: ZERO,
    uwords: ZERO,
    frames: ZERO,
    cost: 0,
};

fn max(a: u32, b: u32) -> u32 {
    if a > b { a } else { b }
}

fn round(width: u32, bits: u32) -> u32 {
    if bits == 0 {
        0
    } else {
        ((width as u64).wrapping_add(bits as u64).wrapping_sub(1) / bits as u64) as u32
    }
}

// The C evaluator saturates cell counts.
// Its unsigned word count can wrap only after the cell count already exceeds the memory limit.
fn add(a: u32, b: u32, words: bool) -> u32 {
    if words {
        a.wrapping_add(b)
    } else {
        a.saturating_add(b)
    }
}

fn peak(l: Extra, r: Extra) -> Extra {
    Extra {
        off: max(l.off, r.off),
        on: max(l.on, r.on),
    }
}

// The left child reads `x` cells or words and writes `y`.
fn space(op: u32, l: Extra, r: Extra, x: u32, y: u32, words: bool) -> Extra {
    match_tag! { op;
        OP_PAIR => Extra {
            off: r.off,
            on: max(max(l.off, l.on), r.on),
        },
        OP_COMP => Extra {
            off: max(add(y, max(l.off, r.on), words), r.off),
            on: add(y, l.on, words),
        },
        OP_DISCONNECT => {
            let inner = max(add(x, l.on, words), max(l.off, r.on));
            Extra {
                off: max(add(y, inner, words), r.off),
                on: x,
            }
        },
        _ => peak(l, r),
    }
}

fn combine(op: u32, l: Bounds, r: Bounds, x: u32, y: u32, b: u32, bits: u32) -> Bounds {
    let sum = l.cost.saturating_add(r.cost);
    let q = max(l.frames.on.saturating_add(1), r.frames.on);

    let (frames, cost) = match_tag! { op;
        OP_PAIR => (
            Extra {
                off: max(l.frames.off, r.frames.off),
                on: max(l.frames.off, r.frames.on),
            },
            sum,
        ),
        OP_COMP => (
            Extra {
                off: max(l.frames.off, r.frames.on).saturating_add(1),
                on: q,
            },
            sum.saturating_add(y),
        ),
        OP_DISCONNECT => (
            Extra {
                off: q.saturating_add(1),
                on: q,
            },
            sum.saturating_add(x)
                .saturating_add(x)
                .saturating_add(y)
                .saturating_add(b),
        ),
        _ => (peak(l.frames, r.frames), max(l.cost, r.cost)),
    };

    Bounds {
        cells: space(op, l.cells, r.cells, x, y, false),
        uwords: space(op, l.uwords, r.uwords, round(x, bits), round(y, bits), true),
        frames,
        cost: cost.saturating_add(COST_OVERHEAD),
    }
}

fn child(rows: &[Bounds], i: usize, j: usize, present: bool) -> Result<Bounds, AdmissionError> {
    if !present {
        return Ok(HIDDEN_BOUNDS);
    }
    if j >= i {
        return Err(AdmissionError::InvalidDag);
    }
    if j >= rows.len() {
        return Err(AdmissionError::InvalidDag);
    }

    Ok(rows[j])
}

fn step(
    tys: &[TyEntry],
    nodes: &[Node],
    costs: &[u32],
    rows: &[Bounds],
    i: usize,
    bits: u32,
) -> Result<Bounds, AdmissionError> {
    use AdmissionError::InvalidDag;

    if i >= nodes.len() {
        return Err(InvalidDag);
    }
    let n = nodes[i];
    let src = n.src_ty as usize;
    let tgt = n.tgt_ty as usize;
    if src >= tys.len() {
        return Err(InvalidDag);
    }
    if tgt >= tys.len() {
        return Err(InvalidDag);
    }

    let li = n.left as usize;
    let has_left = matches!(n.op, OP_INJL..=OP_ASSERTL | OP_PAIR | OP_DISCONNECT);
    let has_right = matches!(
        n.op,
        OP_COMP | OP_CASE | OP_ASSERTR | OP_PAIR | OP_DISCONNECT
    );
    let mut l = checked!(v: child(rows, i, li, has_left));
    let r = checked!(v: child(rows, i, n.right as usize, has_right));

    let mut x = 0;
    let mut y = 0;
    let mut b = 0;
    match n.op {
        OP_IDEN => l.cost = tys[src].bit_width,
        OP_WITNESS | OP_WORD => l.cost = tys[tgt].bit_width,
        OP_JET => {
            let j = n.aux0 as usize;
            if j >= costs.len() {
                return Err(InvalidDag);
            }
            l.cost = costs[j];
        }
        OP_COMP | OP_DISCONNECT => {
            if li >= nodes.len() {
                return Err(InvalidDag);
            }
            let left = nodes[li];
            let mid = left.tgt_ty as usize;
            if mid >= tys.len() {
                return Err(InvalidDag);
            }
            let ty = tys[mid];
            y = ty.bit_width;

            if n.op == OP_DISCONNECT {
                if ty.tag != TY_PROD {
                    return Err(InvalidDag);
                }
                let a = left.src_ty as usize;
                let first = ty.left as usize;
                if a >= tys.len() {
                    return Err(InvalidDag);
                }
                if first >= tys.len() {
                    return Err(InvalidDag);
                }
                x = tys[a].bit_width;
                b = tys[first].bit_width;
            }
        }
        OP_UNIT | OP_INJL | OP_INJR | OP_TAKE | OP_DROP | OP_PAIR | OP_CASE | OP_ASSERTL
        | OP_ASSERTR => {}
        _ => return Err(InvalidDag),
    }

    Ok(combine(n.op, l, r, x, y, b, bits))
}

/// Compute consensus totals for the live DAG with the root last.
/// Supply type widths in bits and jet costs excluding overhead.
/// Each child occurrence contributes to the cost, even when two edges share a child.
pub fn consensus_bounds_into(
    tys: &[TyEntry],
    nodes: &[Node],
    jet_costs: &[u32],
    uword_bit: u32,
    rows: &mut [Bounds],
) -> Result<Totals, AdmissionError> {
    if uword_bit == 0 {
        return Err(AdmissionError::InvalidWordSize);
    }
    if nodes.len() > crate::codec::DAG_LEN_MAX as usize {
        return Err(AdmissionError::InvalidDag);
    }

    let mut left = nodes.len();
    let mut status = Err(AdmissionError::InvalidDag);
    while left > 0 {
        let i = nodes.len().wrapping_sub(left);
        left -= 1;
        if i >= rows.len() {
            status = Err(AdmissionError::Workspace);
            break;
        }
        status = step(tys, nodes, jet_costs, rows, i, uword_bit);
        match status {
            Ok(v) => rows[i] = v,
            Err(_) => break,
        }
    }

    let root = checked!(v: status);
    let last = nodes.len().wrapping_sub(1);
    if last >= nodes.len() {
        return Err(AdmissionError::InvalidDag);
    }
    let n = nodes[last];
    let s = n.src_ty as usize;
    let t = n.tgt_ty as usize;
    if s >= tys.len() {
        return Err(AdmissionError::InvalidDag);
    }
    if t >= tys.len() {
        return Err(AdmissionError::InvalidDag);
    }

    let a = tys[s].bit_width;
    let b = tys[t].bit_width;
    Ok(Totals {
        cells: a
            .saturating_add(b)
            .saturating_add(max(root.cells.off, root.cells.on)),
        uwords: round(a, uword_bit)
            .wrapping_add(round(b, uword_bit))
            .wrapping_add(max(root.uwords.off, root.uwords.on)),
        frames: IO_EXTRA_FRAMES.saturating_add(root.frames.off),
        cost: root.cost,
    })
}

fn jet_roots_match(nodes: &[Node], roots: &[NodeRoots], cmrs: &[[u8; 32]]) -> bool {
    if roots.len() != nodes.len() {
        return false;
    }

    let mut left = nodes.len();
    while left > 0 {
        left -= 1;
        let n = nodes[left];
        if n.op == OP_JET {
            let id = n.aux0 as usize;
            if id >= cmrs.len() || crate::jets::tx::compare(&roots[left].cmr, &cmrs[id]) != 0 {
                return false;
            }
        }
    }

    true
}

/// Price a live arena with the selected profile's costs.
/// Each jet must have that profile's catalog commitment at its executable ID.
/// A mismatch returns [`AdmissionError::InvalidDag`] before any scratch rows are written.
pub fn consensus_bounds_profile_into(
    profile: crate::codec::Profile,
    tys: &[TyEntry],
    nodes: &[Node],
    roots: &[NodeRoots],
    uword_bit: u32,
    rows: &mut [Bounds],
) -> Result<Totals, AdmissionError> {
    let (costs, cmrs): (&[u32], &[[u8; 32]]) = match profile {
        Profile::Core(_) => (&CORE_JET_COSTS, &CORE_JET_CMRS),
        Profile::Bitcoin => (&BITCOIN_JET_COSTS, &BITCOIN_JET_CMRS),
        Profile::Elements => (&ELEMENTS_JET_COSTS, &ELEMENTS_JET_CMRS),
    };

    if !jet_roots_match(nodes, roots, cmrs) {
        return Err(AdmissionError::InvalidDag);
    }

    consensus_bounds_into(tys, nodes, costs, uword_bit, rows)
}

fn milliweight(wu: u64) -> u64 {
    let capped = if wu > BUDGET_MAX { BUDGET_MAX } else { wu };
    capped.wrapping_mul(1000)
}

/// Check memory first, then the inclusive upper and exclusive lower cost limits in weight units.
pub fn check_consensus_admission(
    total: Totals,
    min_cost: u64,
    budget: u64,
) -> Result<(), AdmissionError> {
    if total.cells > CELLS_MAX {
        return Err(AdmissionError::ExecMemory);
    }

    let cost = total.cost as u64;
    if cost > milliweight(budget) {
        return Err(AdmissionError::ExecBudget);
    }
    if cost <= milliweight(min_cost) {
        return Err(AdmissionError::Overweight);
    }

    Ok(())
}

/// Apply `CHECK_ALL` to the live prefix after one successful tracked execution.
pub fn check_coverage(
    nodes: &[Node],
    count: usize,
    visit_mask: &[u8],
) -> Result<(), AdmissionError> {
    let mut left = count;
    let mut status = Ok(());

    while left > 0 {
        left -= 1;
        if left >= nodes.len() {
            status = Err(AdmissionError::Workspace);
            break;
        }
        if left >= visit_mask.len() {
            status = Err(AdmissionError::Workspace);
            break;
        }

        let required = if nodes[left].op == OP_CASE {
            VISIT_EXEC | VISIT_LEFT | VISIT_RIGHT
        } else {
            VISIT_EXEC
        };
        if visit_mask[left] & required != required {
            status = Err(AdmissionError::AntiDos);
            break;
        }
    }

    status
}

#[cfg(test)]
mod tests {
    use super::{AdmissionError::*, *};
    use crate::codec::{Mode::Redeem, Profile};
    use crate::jets::core::JET_ADD_32;
    use crate::test_arena::{Arena, assemble};

    fn fold(a: &Arena, bits: u32) -> (Vec<Bounds>, Totals) {
        let mut rows = vec![HIDDEN_BOUNDS; a.node_len];
        let tot = consensus_bounds_into(
            &a.tys[..a.ty_len],
            &a.nodes[..a.node_len],
            &[],
            bits,
            &mut rows,
        )
        .unwrap();

        assert_eq!(tot.cost, a.bounds(&[])[a.node_len - 1].cost);
        (rows, tot)
    }

    fn extra(off: u32, on: u32) -> Extra {
        Extra { off, on }
    }

    fn totals(cells: u32, uwords: u32, frames: u32, cost: u32) -> Totals {
        Totals {
            cells,
            uwords,
            frames,
            cost,
        }
    }

    #[test]
    fn prices_require_the_selected_profiles_commitments() {
        let invalid = Err(InvalidDag);

        for (profile, bitcoin, elements) in [
            (Profile::Bitcoin, Ok(346), invalid),
            (Profile::Elements, invalid, Ok(359)),
        ] {
            let (a, _, _) = assemble(profile, &[0xaf, 0x80, 0x40], &[0x80], Redeem).unwrap();
            let nodes = &a.nodes[..a.node_len];
            let roots = &a.roots[..a.node_len];

            for bits in [16, 64] {
                let price = |profile, roots: &[NodeRoots]| {
                    consensus_bounds_profile_into(
                        profile,
                        &a.tys[..a.ty_len],
                        nodes,
                        roots,
                        bits,
                        &mut [HIDDEN_BOUNDS; 3],
                    )
                    .map(|total| total.cost)
                };

                assert_eq!(price(Profile::Elements, roots), elements);
                for p in [Profile::Bitcoin, Profile::Core(true), Profile::Core(false)] {
                    assert_eq!(price(p, roots), bitcoin);
                }

                assert_eq!(price(Profile::Bitcoin, &roots[..2]), invalid);
                assert_eq!(price(Profile::Elements, &roots[..2]), invalid);
            }
        }
    }

    #[test]
    fn mismatched_jet_ids_leave_scratch_unchanged() {
        let mut a = Arena::new();
        let (word, bit) = (a.word(5), a.word(0));
        let (src, tgt) = (a.prod(word, word), a.prod(bit, word));
        a.core_jet(src, tgt, JET_ADD_32);

        let mut rows = [HIDDEN_BOUNDS];
        let price = |nodes: &[Node], rows: &mut [Bounds]| {
            consensus_bounds_profile_into(
                Profile::Core(false),
                &a.tys,
                nodes,
                &a.roots[..1],
                64,
                rows,
            )
        };

        assert!(price(&a.nodes[..1], &mut rows).is_ok());

        let saved = rows;
        for id in [0, u32::MAX] {
            a.nodes[0].aux0 = id;
            assert_eq!(
                price(&a.nodes[..1], &mut rows),
                Err(AdmissionError::InvalidDag)
            );
            assert_eq!(rows, saved);
        }
    }

    #[test]
    fn decoded_disconnect_counts_intermediate_words() {
        let (arena, _, _) = assemble(
            Profile::Core(false),
            &[0xc9, 0x09, 0x20, 0x74, 0x90, 0x40],
            &[],
            Redeem,
        )
        .unwrap();

        assert_eq!(fold(&arena, 64).1.uwords, 13);
    }

    #[test]
    fn pair_and_composition_account_for_tail_calls() {
        let mut a = Arena::new();
        let bit = a.word(0);
        let (two, id) = (a.prod(bit, bit), a.iden(bit));

        let c = a.comp(id, id);
        let tail = a.comp(id, c);
        let pair = a.pair(tail, id, two);

        let (rows, total) = fold(&a, 64);
        let (t, p) = (rows[tail as usize], rows[pair as usize]);

        assert_eq!((t.cells, t.frames), (extra(2, 1), extra(2, 1)));
        assert_eq!(
            (p.cells, p.uwords, p.frames),
            (extra(0, 2), p.cells, extra(2, 2))
        );
        assert_eq!(total, totals(5, 4, 4, 706));
    }

    #[test]
    fn nested_disconnect_rounds_each_frame_separately() {
        let mut a = Arena::new();
        let (bit, hash) = (a.word(0), a.word(8));
        let b = a.prod(bit, bit);
        let bc = a.prod(b, bit);
        let (bd, input) = (a.prod(b, bc), a.prod(hash, bit));

        let (w, id) = (a.witness(input, bc, 0, 3), a.iden(bit));
        let d = a.disconnect(w, id, bc);
        let root = a.disconnect(w, d, bd);

        let (rows, total) = fold(&a, 64);

        assert_eq!(rows[w as usize].cells, ZERO);
        assert_eq!(a.bounds(&[])[w as usize].extra_cells, 3);
        assert_eq!(rows[d as usize].cost, 823);

        let r = rows[root as usize];
        assert_eq!(
            (r.cells, r.uwords, r.frames),
            (extra(260, 257), extra(6, 5), extra(2, 1))
        );
        assert_eq!(total, totals(266, 8, 4, 1545));
        assert_eq!(fold(&a, 32).1.uwords, 12);
    }

    #[test]
    fn admission_checks_memory_before_the_cost_interval() {
        let limit = crate::analysis::CONSENSUS_MAX_COST;

        for (cells, cost, min, max, want) in [
            (CELLS_MAX + 1, 1001, 1, 1, Err(ExecMemory)),
            (CELLS_MAX, 1001, 1, 1, Err(ExecBudget)),
            (CELLS_MAX, 1000, 1, 1, Err(Overweight)),
            (CELLS_MAX, 1000, 0, 1, Ok(())),
            (0, limit, 4_000_049, u64::MAX, Ok(())),
            (0, limit, u64::MAX, u64::MAX, Err(Overweight)),
            (0, limit + 1, u64::MAX, u64::MAX, Err(ExecBudget)),
        ] {
            assert_eq!(
                check_consensus_admission(totals(cells, u32::MAX, u32::MAX, cost), min, max),
                want
            );
        }
    }

    #[test]
    fn cost_saturates_and_word_rounding_handles_extreme_widths() {
        let mut a = Arena::new();
        let mut id = a.iden(a.one);
        for _ in 0..32 {
            id = a.comp(id, id);
        }

        assert_eq!(fold(&a, 64).1.cost, u32::MAX);
        assert_eq!(round(u32::MAX, 64), 1 << 26);
        assert_eq!(
            consensus_bounds_into(&[], &[], &[], 0, &mut []),
            Err(InvalidWordSize)
        );
    }

    #[test]
    fn coverage_requires_both_case_arms_and_every_live_node() {
        let mut a = Arena::new();
        let bit = a.sum(a.one, a.one);
        let (src, arg) = (a.prod(bit, a.one), a.prod(a.one, a.one));

        let u = a.unit(arg);
        a.assertl(u, src);
        a.assertr(u, src);
        a.case(u, u, src);

        assert_eq!(check_coverage(&a.nodes, a.node_len, &[1, 1, 1, 7]), Ok(()));

        for mask in [[0, 1, 1, 7], [1, 1, 1, 3], [1, 1, 1, 5], [1, 1, 1, 6]] {
            assert_eq!(check_coverage(&a.nodes, a.node_len, &mask), Err(AntiDos));
        }

        assert_eq!(check_coverage(&a.nodes, a.node_len, &[]), Err(Workspace));
    }
}
