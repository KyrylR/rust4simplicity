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
    fn check_max_cells(got: usize, bound: &'static str) -> Result<(), Self> {
        (got <= MAX_CELLS)
            .then_some(())
            .ok_or(Self::MaxCellsExceeded {
                got,
                max: MAX_CELLS,
                bound,
            })
    }

    fn check_max_frames(got: usize, bound: &'static str) -> Result<(), Self> {
        (got <= MAX_FRAMES)
            .then_some(())
            .ok_or(Self::MaxFramesExceeded {
                got,
                max: MAX_FRAMES,
                bound,
            })
    }

    pub(super) fn check_program(program: &crate::RedeemNode) -> Result<(), Self> {
        let src = program.arrow().source.bit_width();
        let tgt = program.arrow().target.bit_width();
        let b = program.bounds();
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
            Self::check_max_cells(got, bound)?;
        }
        for (got, bound) in [
            (b.extra_frames, "extra frames"),
            (
                b.extra_frames
                    .saturating_add(crate::analysis::IO_EXTRA_FRAMES),
                "extra frames + fixed overhead",
            ),
        ] {
            Self::check_max_frames(got, bound)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Cost, NodeBounds};

    #[test]
    fn u1_width_prices_do_not_wrap() {
        assert_eq!(Cost::of_type(usize::MAX), Cost::from_milliweight(u32::MAX));
        assert!(!NodeBounds::iden(usize::MAX).cost.is_consensus_valid());
    }

    #[test]
    fn u2_comp_and_disconnect_propagate_overflow() {
        let unit = NodeBounds::unit();
        let large = NodeBounds::witness(usize::MAX);
        for bound in [
            NodeBounds::comp(large, unit, 1),
            NodeBounds::disconnect(large, unit, 1, usize::MAX, 1),
        ] {
            assert!(LimitError::check_max_cells(bound.extra_cells, "intermediate").is_err());
            assert!(!bound.cost.is_consensus_valid());
        }
    }

    #[test]
    fn u3_reports_frame_limit() {
        assert!(matches!(
            LimitError::check_max_frames(usize::MAX, "frames"),
            Err(LimitError::MaxFramesExceeded {
                got: usize::MAX,
                max: MAX_FRAMES,
                ..
            })
        ));
        assert!(LimitError::check_max_frames(MAX_FRAMES, "frames").is_ok());
    }
}
