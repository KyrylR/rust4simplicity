// SPDX-License-Identifier: MIT OR Apache-2.0

//! Bit Machine Resource Limits

use core::fmt;
use std::error;

const MAX_CELLS: usize = simplicity_core::types::MAX_CELLS as usize;
const MAX_FRAMES: usize = 1024 * 1024;

#[non_exhaustive]
#[derive(Clone, Debug)]
pub enum LimitError {
    /// The machine exhausted its execution step budget.
    MaxStepsExceeded,
    /// The program cannot be represented within the machine's buffers.
    InvalidBounds,
    MaxCellsExceeded {
        /// The number of cells needed by the program.
        got: usize,
        /// The maximum allowed number of cells.
        max: usize,
        /// A description of which cell count exceeded the limit.
        bound: &'static str,
    },
    MaxFramesExceeded {
        /// The number of frames needed by the program.
        got: usize,
        /// The maximum allowed number of frames.
        max: usize,
        /// A description of which frame count exceeded the limit.
        bound: &'static str,
    },
}

impl fmt::Display for LimitError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let (limit, got, max, bound) = match self {
            Self::MaxStepsExceeded => return f.write_str("execution step budget exhausted"),
            Self::InvalidBounds => return f.write_str("invalid program or execution bounds"),
            Self::MaxCellsExceeded { got, max, bound } => ("cells", got, max, bound),
            Self::MaxFramesExceeded { got, max, bound } => ("frames", got, max, bound),
        };
        write!(
            f,
            "maximum number of {limit} exceeded (needed {got}, maximum {max}) (bound: {bound})"
        )
    }
}
impl error::Error for LimitError {}

impl LimitError {
    fn check(got: usize, max: usize, bound: &'static str, cells: bool) -> Result<(), Self> {
        (got <= max).then_some(()).ok_or(if cells {
            Self::MaxCellsExceeded { got, max, bound }
        } else {
            Self::MaxFramesExceeded { got, max, bound }
        })
    }

    pub(super) fn check_program(program: &crate::RedeemNode) -> Result<(), Self> {
        let (src, tgt, b) = (
            program.arrow().source.bit_width(),
            program.arrow().target.bit_width(),
            program.bounds(),
        );
        let io = src.saturating_add(tgt);
        for (got, bound) in [
            (src, "source type width"),
            (tgt, "target type width"),
            (b.extra_cells, "extra cells"),
            (io, "source + target type widths"),
            (
                io.saturating_add(b.extra_cells),
                "source + target type widths + extra cells",
            ),
        ] {
            Self::check(got, MAX_CELLS, bound, true)?;
        }
        for (got, bound) in [
            (b.extra_frames, "extra frames"),
            (
                b.extra_frames
                    .saturating_add(crate::analysis::IO_EXTRA_FRAMES),
                "extra frames + fixed overhead",
            ),
        ] {
            Self::check(got, MAX_FRAMES, bound, false)?;
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn limit_overflow_and_frame_checks() {
    use crate::{Cost, NodeBounds};
    assert_eq!(Cost::of_type(usize::MAX), Cost::from_milliweight(u32::MAX));
    assert!(!NodeBounds::iden(usize::MAX).cost.is_consensus_valid());
    let (unit, large) = (NodeBounds::unit(), NodeBounds::witness(usize::MAX));
    for b in [
        NodeBounds::comp(large, unit, 1),
        NodeBounds::disconnect(large, unit, 1, usize::MAX, 1),
    ] {
        assert!(LimitError::check(b.extra_cells, MAX_CELLS, "intermediate", true).is_err());
        assert!(!b.cost.is_consensus_valid());
    }
    assert!(matches!(
        LimitError::check(usize::MAX, MAX_FRAMES, "frames", false),
        Err(LimitError::MaxFramesExceeded {
            got: usize::MAX,
            max: MAX_FRAMES,
            ..
        })
    ));
    assert!(LimitError::check(MAX_FRAMES, MAX_FRAMES, "frames", false).is_ok());
}
