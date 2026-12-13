// SPDX-License-Identifier: MIT OR Apache-2.0

//! Estimate the cost and memory required to execute a Simplicity expression.

use std::fmt;

#[cfg(feature = "bitcoin")]
use bitcoin::VarInt;
#[cfg(feature = "serde")]
use serde::Serialize;
use simplicity_core::{analysis as engine, node::*, types};

use crate::{arena::BLANK_NODE, jet::Jet, value::Word};

pub(crate) const IO_EXTRA_FRAMES: usize = engine::IO_EXTRA_FRAMES as usize;

/// CPU cost in milliweight units.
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
        Self(saturate(bit_width))
    }

    /// Construct a cost from milliweight units.
    pub const fn from_milliweight(milliweight: u32) -> Self {
        Cost(milliweight)
    }

    /// Return whether the cost is allowed by consensus.
    pub fn is_consensus_valid(self) -> bool {
        engine::is_consensus_cost_valid(self.0)
    }

    /// Return whether the cost is within the budget of the given script witness.
    #[cfg(feature = "bitcoin")]
    pub fn is_budget_valid(self, script_witness: &[Vec<u8>]) -> bool {
        self.0 <= Self::budget_wu(script_witness).saturating_mul(1000)
    }

    /// Return the shortest annex length that covers the deficit, or `None` if the witness already pays for execution.
    #[cfg(feature = "bitcoin")]
    pub fn get_annex_padding_size(self, script_witness: &[Vec<u8>]) -> Option<usize> {
        let weight = self.0.div_ceil(1000);
        let budget = Self::budget_wu(script_witness);
        if weight <= budget {
            return None;
        }

        // Appending an annex can also enlarge the witness count prefix.
        let count = script_witness.len();
        let growth = VarInt::from(count + 1).size() - VarInt::from(count).size();
        let deficit = ((weight - budget) as usize).saturating_sub(growth);

        // Subtract the length prefix and keep the smallest valid annex for that prefix size.
        Some(match deficit {
            0..=253 => deficit.saturating_sub(1).max(1),
            254..=65_538 => (deficit - 3).max(253),
            _ => (deficit - 5).max(65_536),
        })
    }

    /// Return the padding annex with a `0x50` marker followed by zeroes.
    /// See [`Self::get_annex_padding_size`] for its length.
    #[cfg(feature = "elements")]
    pub fn get_padding(self, script_witness: &[Vec<u8>]) -> Option<Vec<u8>> {
        self.get_annex_padding_size(script_witness).map(|len| {
            let mut annex = vec![0x00; len];
            annex[0] = 0x50;
            annex
        })
    }

    #[cfg(feature = "bitcoin")]
    fn budget_wu(script_witness: &[Vec<u8>]) -> u32 {
        let len: usize = VarInt::from(script_witness.len()).size()
            + script_witness
                .iter()
                .map(|i| VarInt::from(i.len()).size() + i.len())
                .sum::<usize>();
        saturate(len).saturating_add(50)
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

/// Upper bounds on the resources a node needs on the Bit Machine.
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct NodeBounds {
    /// Upper bound on extra cells (bits) beyond source and target types.
    pub extra_cells: usize,
    /// Upper bound on extra frames beyond the two I/O frames.
    pub extra_frames: usize,
    /// CPU cost in milliweight units.
    pub cost: Cost,
}

macro_rules! impl_bounds {
    (un: $($name:ident => $op:ident),*) => {$(
        pub fn $name(child: Self) -> Self {
            Self::step($op, child, child, [0; 3], Cost(0))
        }
    )*};
    (bin: $($name:ident => $op:ident),*) => {$(
        pub fn $name(left: Self, right: Self) -> Self {
            Self::step($op, left, right, [0; 3], Cost(0))
        }
    )*};
}

impl NodeBounds {
    pub const fn unit() -> Self {
        Self {
            extra_cells: 0,
            extra_frames: 0,
            cost: Cost::OVERHEAD,
        }
    }

    pub const fn fail() -> Self {
        Self {
            cost: Cost::NEVER_EXECUTED,
            ..Self::unit()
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

    impl_bounds!(un:
        injl => OP_INJL,
        injr => OP_INJR,
        take => OP_TAKE,
        drop => OP_DROP,
        assertl => OP_ASSERTL,
        assertr => OP_ASSERTR
    );
    impl_bounds!(bin: case => OP_CASE, pair => OP_PAIR);

    fn leaf(op: u32, width: usize, price: Cost) -> Self {
        Self::step(op, Self::unit(), Self::unit(), [width, width, 0], price)
    }

    fn step(op: u32, left: Self, right: Self, widths: [usize; 3], price: Cost) -> Self {
        // The engine reads the source and target widths from the left child.
        // Disconnect also needs the width of the target's first component.
        let mut tys = widths.map(|width| types::TyEntry {
            bit_width: saturate(width),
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
        let children = [left, right].map(|b| engine::NodeBounds {
            extra_cells: saturate(b.extra_cells),
            extra_frames: saturate(b.extra_frames),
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
}

const fn saturate(value: usize) -> u32 {
    if value > u32::MAX as usize {
        u32::MAX
    } else {
        value as u32
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cost_and_padding() {
        assert_eq!(Cost::OVERHEAD.0, engine::COST_OVERHEAD);

        #[cfg(feature = "bitcoin")]
        {
            let mw = Cost::from_milliweight;
            for (cost, wu) in [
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
                assert_eq!(bitcoin::Weight::from(cost), bitcoin::Weight::from_wu(wu));
            }

            let (empty, items_252) = (51_000, (1 + 252 + 50) * 1000);
            for (cost, mut witness, expected) in [
                (mw(0), vec![], None),
                (mw(empty), vec![], None),
                (mw(empty + 1), vec![], Some(1)),
                (mw(empty + 50_000), vec![], Some(49)),
                (mw(empty + 253_000), vec![], Some(252)),
                (mw(empty + 254_000), vec![], Some(253)),
                (mw(empty + 256_000), vec![], Some(253)),
                (mw(empty + 257_000), vec![], Some(254)),
                (mw(empty + 65_538_000), vec![], Some(65_535)),
                (mw(empty + 65_539_000), vec![], Some(65_536)),
                (mw(empty + 65_541_000), vec![], Some(65_536)),
                (mw(empty + 65_542_000), vec![], Some(65_537)),
                (mw(items_252 + 10_000), vec![vec![]; 252], Some(7)),
                (
                    mw(8_045_103),
                    vec![vec![], vec![0; 497], vec![0; 32], vec![0; 33]],
                    Some(7_424),
                ),
                (Cost::CONSENSUS_MAX, vec![], Some(3_999_994)),
            ] {
                let size = cost.get_annex_padding_size(&witness);
                assert_eq!(size, expected, "cost {cost}");

                #[cfg(feature = "elements")]
                {
                    let annex = cost.get_padding(&witness);
                    assert_eq!(annex.as_ref().map(Vec::len), expected);
                    if let Some(a) = annex {
                        assert!(a[0] == 0x50 && a[1..].iter().all(|&b| b == 0));
                    }
                }

                let Some(size) = size else {
                    assert!(cost.is_budget_valid(&witness));
                    continue;
                };

                assert!(!cost.is_budget_valid(&witness));
                witness.push(vec![0; size]);
                assert!(cost.is_budget_valid(&witness));

                if size > 1 {
                    witness.last_mut().unwrap().pop();
                    assert!(!cost.is_budget_valid(&witness));
                }
            }
        }
    }
}
