//! Consensus resource limits for a decoded DAG. The off/on components
//! describe the tail-call machine in eval.c. Use [crate::analysis] instead
//! for the buffers of [crate::bit_machine::exec_into].

#![allow(clippy::question_mark, reason = "explicit matches for extraction")]

use crate::analysis::{COST_OVERHEAD, IO_EXTRA_FRAMES};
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

const ZERO: Extra = Extra { off: 0, on: 0 };
/// Hidden children are absent from the live arena and contribute zero.
pub const HIDDEN_BOUNDS: Bounds = Bounds {
    cells: ZERO,
    uwords: ZERO,
    frames: ZERO,
    cost: 0,
};

#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub struct Totals {
    pub cells: u32,
    pub uwords: u32,
    pub frames: u32,
    /// Milliweight units, including overhead.
    pub cost: u32,
}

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

// C clips cell counts. Its unsigned UWORD sums can wrap only after
// saturation of the cell count, when memory admission already fails.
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

// x and y are the input and output widths of the left child.
fn space(op: u32, l: Extra, r: Extra, x: u32, y: u32, words: bool) -> Extra {
    if op == OP_PAIR {
        Extra {
            off: r.off,
            on: max(max(l.off, l.on), r.on),
        }
    } else if op == OP_COMP {
        Extra {
            off: max(add(y, max(l.off, r.on), words), r.off),
            on: add(y, l.on, words),
        }
    } else if op == OP_DISCONNECT {
        let inner = max(add(x, l.on, words), max(l.off, r.on));
        Extra {
            off: max(add(y, inner, words), r.off),
            on: x,
        }
    } else {
        peak(l, r)
    }
}

fn combine(op: u32, l: Bounds, r: Bounds, x: u32, y: u32, b: u32, bits: u32) -> Bounds {
    let sum = l.cost.saturating_add(r.cost);
    let q = max(l.frames.on.saturating_add(1), r.frames.on);
    let (frames, cost) = if op == OP_PAIR {
        (
            Extra {
                off: max(l.frames.off, r.frames.off),
                on: max(l.frames.off, r.frames.on),
            },
            sum,
        )
    } else if op == OP_COMP {
        (
            Extra {
                off: max(l.frames.off, r.frames.on).saturating_add(1),
                on: q,
            },
            sum.saturating_add(y),
        )
    } else if op == OP_DISCONNECT {
        (
            Extra {
                off: q.saturating_add(1),
                on: q,
            },
            sum.saturating_add(x)
                .saturating_add(x)
                .saturating_add(y)
                .saturating_add(b),
        )
    } else {
        (peak(l.frames, r.frames), max(l.cost, r.cost))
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
    let mut l = match child(rows, i, li, has_left) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let r = match child(rows, i, n.right as usize, has_right) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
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

/// Fold an exact live prefix with its profile's jet costs (excluding
/// overhead). Each occurrence counts, even for repeated child indices.
/// The last row is the root. Widths in the supplied types are in bits.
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
    let root = match status {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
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

/// Price a live arena with the selected profile's costs. Each jet must
/// have that profile's catalog commitment at its executable ID. A mismatch
/// returns [`AdmissionError::InvalidDag`] before any scratch rows are written.
pub fn consensus_bounds_profile_into(
    profile: crate::codec::Profile,
    tys: &[TyEntry],
    nodes: &[Node],
    roots: &[NodeRoots],
    uword_bit: u32,
    rows: &mut [Bounds],
) -> Result<Totals, AdmissionError> {
    use crate::codec::Profile;
    use crate::jets::{bitcoin, core, elements};
    let (costs, cmrs): (&[u32], &[[u8; 32]]) = match profile {
        Profile::Core(_) => (&core::CORE_JET_COSTS, &core::CORE_JET_CMRS),
        Profile::Bitcoin => (&bitcoin::BITCOIN_JET_COSTS, &bitcoin::BITCOIN_JET_CMRS),
        Profile::Elements => (&elements::ELEMENTS_JET_COSTS, &elements::ELEMENTS_JET_CMRS),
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

/// Apply memory, then the upper and lower limits in WU, in consensus order.
pub fn check_consensus_admission(
    total: Totals,
    min_cost: u64,
    budget: u64,
) -> Result<(), AdmissionError> {
    if total.cells > CELLS_MAX {
        Err(AdmissionError::ExecMemory)
    } else if total.cost as u64 > milliweight(budget) {
        Err(AdmissionError::ExecBudget)
    } else if total.cost as u64 <= milliweight(min_cost) {
        Err(AdmissionError::Overweight)
    } else {
        Ok(())
    }
}

/// CHECK_ALL for the live prefix of one successful tracked execution.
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
    use super::*;
    use crate::test_arena::Arena;

    fn fold(a: &Arena, bits: u32) -> (Vec<Bounds>, Totals) {
        let mut rows = vec![HIDDEN_BOUNDS; a.node_len];
        let total = consensus_bounds_into(
            &a.tys[..a.ty_len],
            &a.nodes[..a.node_len],
            &[],
            bits,
            &mut rows,
        )
        .unwrap();
        assert_eq!(total.cost, a.bounds(&[])[a.node_len - 1].cost);
        (rows, total)
    }

    #[test]
    fn admission_binds_verify_to_its_profile() {
        use crate::codec::{self, Profile};
        use crate::infer::{self, assemble_bitcoin_program_into, assemble_elements_program_into};

        for elements in [false, true] {
            let mut a = Arena::new();
            let assemble = if elements {
                assemble_elements_program_into
            } else {
                assemble_bitcoin_program_into
            };
            let sizes = assemble(
                &[0xaf, 0x80, 0x40],
                &[0x80],
                codec::Mode::Redeem,
                &mut [codec::EMPTY_WIRE; 3],
                &mut [],
                &mut [infer::EMPTY_VAR; 160],
                &mut [0; 322],
                &mut [infer::EMPTY_BRANCH; 160],
                &mut [0; 3],
                &mut a.tys,
                &mut a.tmrs,
                &mut a.nodes,
                &mut a.roots,
                &mut [0],
            )
            .unwrap();
            let nodes = &a.nodes[..sizes.nodes];
            let roots = &a.roots[..sizes.nodes];
            for bits in [16, 64] {
                let price = |profile, roots: &[NodeRoots]| {
                    consensus_bounds_profile_into(
                        profile,
                        &a.tys[..sizes.types],
                        nodes,
                        roots,
                        bits,
                        &mut [HIDDEN_BOUNDS; 3],
                    )
                    .map(|total| total.cost)
                };
                let invalid = Err(AdmissionError::InvalidDag);
                assert_eq!(
                    price(Profile::Elements, roots),
                    if elements { Ok(359) } else { invalid }
                );
                for profile in [Profile::Bitcoin, Profile::Core(true), Profile::Core(false)] {
                    assert_eq!(
                        price(profile, roots),
                        if elements { invalid } else { Ok(346) }
                    );
                }
                assert_eq!(price(Profile::Bitcoin, &roots[..2]), invalid);
                assert_eq!(price(Profile::Elements, &roots[..2]), invalid);
            }
        }
    }

    #[test]
    fn admission_checks_nonzero_jet_ids_before_pricing() {
        use crate::codec::Profile;
        use crate::jets::core::JET_ADD_32;
        let mut a = Arena::new();
        let word = a.word(5);
        let bit = a.word(0);
        let src = a.prod(word, word);
        let tgt = a.prod(bit, word);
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
    fn disconnect_wire_rounds_to_thirteen_uwords() {
        use crate::{codec, infer};
        let program = [0xc9, 0x09, 0x20, 0x74, 0x90, 0x40];
        let mut arena = Arena::new();
        let sizes = infer::decode_and_build_arena(
            &program,
            &[],
            codec::Mode::Redeem,
            false,
            &[],
            &mut [codec::EMPTY_WIRE; 8],
            &mut [],
            &mut [infer::EMPTY_VAR; 192],
            &mut [0; 386],
            &mut [infer::EMPTY_BRANCH; 192],
            &mut [0; 8],
            &mut arena.tys,
            &mut arena.tmrs,
            &mut arena.nodes,
            &mut arena.roots,
            &mut [],
        )
        .unwrap();
        arena.ty_len = sizes.types;
        arena.node_len = sizes.nodes;
        assert_eq!(fold(&arena, 64).1.uwords, 13);
    }

    #[test]
    fn right_tail_and_asymmetric_pair() {
        let mut a = Arena::new();
        let bit = a.word(0);
        let two = a.prod(bit, bit);
        let id = a.iden(bit);
        let c = a.comp(id, id);
        let tail = a.comp(id, c);
        let pair = a.pair(tail, id, two);
        let (rows, total) = fold(&a, 64);
        let t = rows[tail as usize];
        assert_eq!(t.cells, Extra { off: 2, on: 1 });
        assert_eq!(t.frames, Extra { off: 2, on: 1 });
        let p = rows[pair as usize];
        assert_eq!(p.cells, Extra { off: 0, on: 2 });
        assert_eq!(p.uwords, p.cells);
        assert_eq!(p.frames, Extra { off: 2, on: 2 });
        assert_eq!(
            total,
            Totals {
                cells: 5,
                uwords: 4,
                frames: 4,
                cost: 706
            }
        );
    }

    #[test]
    fn disconnect_counts_both_copies_and_rounds_each_frame() {
        let mut a = Arena::new();
        let bit = a.word(0);
        let b = a.prod(bit, bit);
        let bc = a.prod(b, bit);
        let bd = a.prod(b, bc);
        let hash = a.word(8);
        let input = a.prod(hash, bit);
        let w = a.witness(input, bc, 0, 3);
        let id = a.iden(bit);
        let d = a.disconnect(w, id, bc);
        let root = a.disconnect(w, d, bd);
        let (rows, total) = fold(&a, 64);
        assert_eq!(rows[w as usize].cells, ZERO);
        assert_eq!(a.bounds(&[])[w as usize].extra_cells, 3);
        assert_eq!(rows[d as usize].cost, 823);
        let r = rows[root as usize];
        assert_eq!(r.cells, Extra { off: 260, on: 257 });
        assert_eq!(r.uwords, Extra { off: 6, on: 5 });
        assert_eq!(r.frames, Extra { off: 2, on: 1 });
        assert_eq!(
            total,
            Totals {
                cells: 266,
                uwords: 8,
                frames: 4,
                cost: 1545
            }
        );
        assert_eq!(fold(&a, 32).1.uwords, 12);
    }

    #[test]
    fn memory_then_budget_then_open_lower_limit() {
        use AdmissionError::*;
        let check = |cells, cost, min, max| {
            check_consensus_admission(
                Totals {
                    cells,
                    uwords: u32::MAX,
                    frames: u32::MAX,
                    cost,
                },
                min,
                max,
            )
        };
        assert_eq!(check(CELLS_MAX + 1, 1001, 1, 1), Err(ExecMemory));
        assert_eq!(check(CELLS_MAX, 1001, 1, 1), Err(ExecBudget));
        assert_eq!(check(CELLS_MAX, 1000, 1, 1), Err(Overweight));
        assert_eq!(check(CELLS_MAX, 1000, 0, 1), Ok(()));
        let k = 4_000_050_000;
        assert_eq!(check(0, k, 4_000_049, u64::MAX), Ok(()));
        assert_eq!(check(0, k, u64::MAX, u64::MAX), Err(Overweight));
        assert_eq!(check(0, k + 1, u64::MAX, u64::MAX), Err(ExecBudget));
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
    fn coverage_checks_each_live_entry_and_each_case_direction() {
        let mut a = Arena::new();
        let bit = a.sum(a.one, a.one);
        let src = a.prod(bit, a.one);
        let arg = a.prod(a.one, a.one);
        let u = a.unit(arg);
        a.assertl(u, src);
        a.assertr(u, src);
        a.case(u, u, src);
        let check = |mask: &[u8]| check_coverage(&a.nodes, a.node_len, mask);
        assert_eq!(check(&[1, 1, 1, 7]), Ok(()));
        for mask in [[0, 1, 1, 7], [1, 1, 1, 3], [1, 1, 1, 5], [1, 1, 1, 6]] {
            assert_eq!(check(&mask), Err(AdmissionError::AntiDos));
        }
        assert_eq!(check(&[]), Err(AdmissionError::Workspace));
    }
}
