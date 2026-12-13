// SPDX-License-Identifier: MIT OR Apache-2.0

//! Check the cell, frame and step limits of the Bit Machine.

use std::{error, fmt};

use crate::{RedeemNode, analysis::IO_EXTRA_FRAMES};

const MAX_CELLS: usize = simplicity_core::types::MAX_CELLS as usize;
const MAX_FRAMES: usize = 1024 * 1024;

/// A resource limit prevented the Bit Machine from running to completion.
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

impl LimitError {
    pub(super) fn check_program(program: &RedeemNode) -> Result<(), Self> {
        let src = program.arrow().source.bit_width();
        let tgt = program.arrow().target.bit_width();
        let bounds = program.bounds();
        let io = src.saturating_add(tgt);

        Self::check_cells(src, "source type width")?;
        Self::check_cells(tgt, "target type width")?;
        Self::check_cells(bounds.extra_cells, "extra cells")?;
        Self::check_cells(io, "source + target type widths")?;
        Self::check_cells(
            io.saturating_add(bounds.extra_cells),
            "source + target type widths + extra cells",
        )?;

        Self::check_frames(bounds.extra_frames, "extra frames")?;
        Self::check_frames(
            bounds.extra_frames.saturating_add(IO_EXTRA_FRAMES),
            "extra frames + fixed overhead",
        )
    }

    fn check_cells(got: usize, bound: &'static str) -> Result<(), Self> {
        (got <= MAX_CELLS)
            .then_some(())
            .ok_or(Self::MaxCellsExceeded {
                got,
                max: MAX_CELLS,
                bound,
            })
    }

    fn check_frames(got: usize, bound: &'static str) -> Result<(), Self> {
        (got <= MAX_FRAMES)
            .then_some(())
            .ok_or(Self::MaxFramesExceeded {
                got,
                max: MAX_FRAMES,
                bound,
            })
    }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Cost, NodeBounds};

    #[test]
    fn limit_overflow_and_frame_checks() {
        assert_eq!(Cost::of_type(usize::MAX), Cost::from_milliweight(u32::MAX));
        assert!(!NodeBounds::iden(usize::MAX).cost.is_consensus_valid());

        let (unit, large) = (NodeBounds::unit(), NodeBounds::witness(usize::MAX));
        for b in [
            NodeBounds::comp(large, unit, 1),
            NodeBounds::disconnect(large, unit, 1, usize::MAX, 1),
        ] {
            assert!(LimitError::check_cells(b.extra_cells, "intermediate").is_err());
            assert!(!b.cost.is_consensus_valid());
        }

        assert!(matches!(
            LimitError::check_frames(usize::MAX, "frames"),
            Err(LimitError::MaxFramesExceeded {
                got: usize::MAX,
                max: MAX_FRAMES,
                ..
            })
        ));
        assert!(LimitError::check_frames(MAX_FRAMES, "frames").is_ok());
    }
}
