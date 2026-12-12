// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::arena::BLANK_NODE;
use crate::jet::Jet;
use crate::value::Word;
use simplicity_core::{analysis as engine, node::*, types};
use std::fmt;

#[cfg(feature = "bitcoin")]
use bitcoin::VarInt;
#[cfg(feature = "serde")]
use serde::Serialize;

/// CPU cost of a Simplicity expression in milli weight units.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct Cost(pub(crate) u32);

impl Cost {
    const OVERHEAD: Self = Cost(engine::COST_OVERHEAD);
    const NEVER_EXECUTED: Self = Cost(0);

    /// Maximum cost allowed by consensus (4M weight units + 50 free WU).
    pub const CONSENSUS_MAX: Self = Cost(engine::CONSENSUS_MAX_COST);

    /// Return the cost of a type with the given bit width.
    pub const fn of_type(bit_width: usize) -> Self {
        Cost(if bit_width > u32::MAX as usize {
            u32::MAX
        } else {
            bit_width as u32
        })
    }

    /// Convert the given milli weight units into cost.
    pub const fn from_milliweight(milliweight: u32) -> Self {
        Cost(milliweight)
    }

    /// Return whether the cost is allowed by consensus.
    pub fn is_consensus_valid(self) -> bool {
        engine::is_consensus_cost_valid(self.0)
    }

    #[cfg(feature = "bitcoin")]
    fn budget_wu(script_witness: &[Vec<u8>]) -> u32 {
        let len: usize = VarInt::from(script_witness.len()).size()
            + script_witness
                .iter()
                .map(|i| VarInt::from(i.len()).size() + i.len())
                .sum::<usize>();
        u32::try_from(len).unwrap_or(u32::MAX).saturating_add(50)
    }

    /// Return whether the cost is within the budget of the given script witness.
    #[cfg(feature = "bitcoin")]
    pub fn is_budget_valid(self, script_witness: &[Vec<u8>]) -> bool {
        self.0 <= Self::budget_wu(script_witness).saturating_mul(1000)
    }

    /// Return the length of the shortest annex that, appended to `script_witness`,
    /// gives enough budget for this cost, or `None` if it already fits.
    #[cfg(feature = "bitcoin")]
    pub fn get_annex_padding_size(self, script_witness: &[Vec<u8>]) -> Option<usize> {
        let (weight, budget) = (self.0.div_ceil(1000), Self::budget_wu(script_witness));
        if weight <= budget {
            return None;
        }
        let growth = VarInt::from(script_witness.len() + 1).size()
            - VarInt::from(script_witness.len()).size();
        let deficit = ((weight - budget) as usize).saturating_sub(growth);
        let pad = match deficit {
            0..=253 => deficit.saturating_sub(2),
            254..=255 => 252,
            256..=65538 => deficit - 4,
            65539..=65540 => 65535,
            _ => deficit - 6,
        };
        Some(pad + 1)
    }

    /// Return the annex bytes (`0x50` followed by zeroes) required as padding,
    /// of length [`Self::get_annex_padding_size`].
    #[cfg(feature = "elements")]
    pub fn get_padding(self, script_witness: &[Vec<u8>]) -> Option<Vec<u8>> {
        self.get_annex_padding_size(script_witness).map(|len| {
            let mut annex = vec![0x00; len];
            annex[0] = 0x50;
            annex
        })
    }
}

impl fmt::Display for Cost {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl std::ops::Add for Cost {
    type Output = Self;
    fn add(self, rhs: Self) -> Self::Output {
        Cost(self.0.saturating_add(rhs.0))
    }
}

#[cfg(feature = "bitcoin")]
impl From<bitcoin::Weight> for Cost {
    fn from(value: bitcoin::Weight) -> Self {
        Self(
            u32::try_from(value.to_wu())
                .unwrap_or(u32::MAX)
                .saturating_mul(1000),
        )
    }
}

#[cfg(feature = "bitcoin")]
impl From<Cost> for bitcoin::Weight {
    fn from(value: Cost) -> Self {
        bitcoin::Weight::from_wu(u64::from(value.0.div_ceil(1000)))
    }
}

/// Bounds on the resources required by a node during execution on the Bit Machine
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct NodeBounds {
    /// Upper bound on extra cells (bits) beyond source and target types.
    pub extra_cells: usize,
    /// Upper bound on extra frames beyond the two I/O frames.
    pub extra_frames: usize,
    /// CPU cost
    pub cost: Cost,
}

macro_rules! impl_bounds {
    (un: $($name:ident => $op:ident),*) => {
        $(pub fn $name(c: Self) -> Self { Self::step($op, c, c, [0; 3], Cost(0)) })*
    };
    (bin: $($name:ident => $op:ident),*) => {
        $(pub fn $name(l: Self, r: Self) -> Self { Self::step($op, l, r, [0; 3], Cost(0)) })*
    };
}

impl NodeBounds {
    fn step(op: u32, l: Self, r: Self, widths: [usize; 3], price: Cost) -> Self {
        let mut tys = widths.map(|w| types::TyEntry {
            bit_width: Cost::of_type(w).0,
            ..types::ty_unit_entry()
        });
        tys[1].tag = types::TY_PROD;
        tys[1].left = 2;
        let parent = Node {
            op,
            left: 0,
            right: 1,
            src_ty: 0,
            tgt_ty: 1,
            ..BLANK_NODE
        };
        let children = [l, r].map(|b| engine::NodeBounds {
            extra_cells: u32::try_from(b.extra_cells).unwrap_or(u32::MAX),
            extra_frames: u32::try_from(b.extra_frames).unwrap_or(u32::MAX),
            cost: b.cost.0,
            max_stack: 1,
        });
        match engine::node_bounds_step(&tys, tys.len(), &[parent; 3], &children, 2, &[price.0]) {
            Ok(b) => Self {
                extra_cells: b.extra_cells as usize,
                extra_frames: b.extra_frames as usize,
                cost: Cost(b.cost),
            },
            Err(engine::AnalysisError::Overflow) => Self {
                extra_cells: usize::MAX,
                extra_frames: usize::MAX,
                cost: Cost(u32::MAX),
            },
            Err(e) => unreachable!("invalid bounds adapter: {e:?}"),
        }
    }

    fn leaf(op: u32, width: usize, price: Cost) -> Self {
        Self::step(op, Self::unit(), Self::unit(), [width, width, 0], price)
    }

    pub const fn unit() -> Self {
        Self {
            extra_cells: 0,
            extra_frames: 0,
            cost: Cost::OVERHEAD,
        }
    }
    pub const fn fail() -> Self {
        Self {
            extra_cells: 0,
            extra_frames: 0,
            cost: Cost::NEVER_EXECUTED,
        }
    }
    pub fn iden(width: usize) -> Self {
        Self::leaf(OP_IDEN, width, Cost(0))
    }
    pub fn witness(width: usize) -> Self {
        Self::leaf(OP_WITNESS, width, Cost(0))
    }
    pub fn jet(jet: &dyn Jet) -> Self {
        Self::leaf(OP_JET, 0, jet.cost())
    }
    pub fn const_word(word: &Word) -> Self {
        Self::leaf(OP_WORD, word.len(), Cost(0))
    }
    pub fn comp(l: Self, r: Self, mid: usize) -> Self {
        Self::step(OP_COMP, l, r, [0, mid, 0], Cost(0))
    }
    pub fn disconnect(l: Self, r: Self, b: usize, src: usize, tgt: usize) -> Self {
        Self::step(OP_DISCONNECT, l, r, [src, tgt, b], Cost(0))
    }
    impl_bounds!(un: injl => OP_INJL, injr => OP_INJR, take => OP_TAKE, drop => OP_DROP, assertl => OP_ASSERTL, assertr => OP_ASSERTR);
    impl_bounds!(bin: case => OP_CASE, pair => OP_PAIR);
}

pub(crate) const IO_EXTRA_FRAMES: usize = engine::IO_EXTRA_FRAMES as usize;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_overhead() {
        assert_eq!(Cost::OVERHEAD.0, engine::COST_OVERHEAD);
    }

    #[test]
    #[cfg(feature = "bitcoin")]
    fn cost_to_weight() {
        let mw = Cost::from_milliweight;
        for (cost, expected_wu) in [
            (Cost::NEVER_EXECUTED, 0),
            (mw(1), 1),
            (mw(999), 1),
            (mw(1_000), 1),
            (mw(1_001), 2),
            (mw(1_999), 2),
            (mw(2_000), 2),
            (Cost::CONSENSUS_MAX, 4_000_050),
            (mw(4_294_967_000), 4_294_967),
            (mw(4_294_967_001), 4_294_968),
            (mw(u32::MAX), 4_294_968),
        ] {
            assert_eq!(
                bitcoin::Weight::from(cost),
                bitcoin::Weight::from_wu(expected_wu)
            );
        }
    }

    #[cfg(feature = "bitcoin")]
    fn padding_vectors() -> Vec<(Cost, Vec<Vec<u8>>, Option<usize>)> {
        let (empty, items_252, mw) = (51_000, (1 + 252 + 50) * 1000, Cost::from_milliweight);
        vec![
            (mw(0), vec![], None),
            (mw(empty), vec![], None),
            (mw(empty + 1), vec![], Some(1)),
            (mw(empty + 50_000), vec![], Some(49)),
            (mw(empty + 253_000), vec![], Some(252)),
            (mw(empty + 254_000), vec![], Some(253)),
            (mw(empty + 65_538_000), vec![], Some(65_535)),
            (mw(empty + 65_539_000), vec![], Some(65_536)),
            (mw(items_252 + 10_000), vec![vec![]; 252], Some(7)),
            (
                mw(8_045_103),
                vec![vec![], vec![0; 497], vec![0; 32], vec![0; 33]],
                Some(7_424),
            ),
            (Cost::CONSENSUS_MAX, vec![], Some(3_999_994)),
        ]
    }

    #[test]
    #[cfg(feature = "bitcoin")]
    fn test_get_annex_padding_size() {
        for (cost, mut witness, expected) in padding_vectors() {
            let size = cost.get_annex_padding_size(&witness);
            assert_eq!(size, expected, "cost {cost}");
            let Some(size) = size else {
                assert!(cost.is_budget_valid(&witness));
                continue;
            };
            assert!(!cost.is_budget_valid(&witness));
            witness.push(vec![0x00; size]);
            assert!(
                cost.is_budget_valid(&witness),
                "{size} bytes do not cover cost {cost}"
            );
            if size > 1 {
                witness.last_mut().expect("non-empty").pop();
                assert!(
                    !cost.is_budget_valid(&witness),
                    "{size} bytes are not minimal for cost {cost}"
                );
            }
        }
    }

    #[test]
    #[cfg(feature = "elements")]
    fn test_get_padding() {
        for (cost, witness, expected) in padding_vectors() {
            let annex = cost.get_padding(&witness);
            assert_eq!(annex.as_ref().map(Vec::len), expected);
            if let Some(annex) = annex {
                assert_eq!(annex[0], 0x50);
                assert!(annex[1..].iter().all(|&b| b == 0x00));
            }
        }
    }
}
