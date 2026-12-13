// SPDX-License-Identifier: MIT OR Apache-2.0

//! Ordinary execution uses the core Bit Machine.
//! Spend verification and frame callbacks share a tail-call evaluator with explicit cell and frame bounds.

mod limits;
#[cfg(test)]
pub(crate) mod parity;
mod trace;
mod tracker;

use std::{error, fmt, sync::Arc};

use simplicity_core::{admission, analysis, bit_machine as machine, codec::Profile};

use crate::arena::Arena;
use crate::dag::InternalSharing;
#[cfg(feature = "bitcoin")]
use crate::jet;
use crate::jet::{JetEnvironment, JetFailed, Run};
use crate::node::RedeemNode;
use crate::types::Final;
use crate::{BitIter, Cmr, FailEntropy, Value};

pub use self::limits::LimitError;
pub use self::tracker::{
    ExecTracker, NoTracker, NodeOutput, PruneTracker, SetTracker, StderrTracker,
};
#[cfg(feature = "bitcoin")]
pub use crate::SpendError;

/// Bits remaining in a read or write frame.
pub type FrameIter<'a> = BitIter<core::iter::Copied<core::slice::Iter<'a, u8>>>;

pub(crate) const INVALID: ExecutionError = ExecutionError::LimitExceeded(LimitError::InvalidBounds);

/// An execution context for a Simplicity program.
pub struct BitMachine {
    data: Vec<u8>,
    input_width: u32,
    source_ty: Arc<Final>,
}

impl BitMachine {
    /// Construct a Bit Machine with enough space to execute the given program.
    pub fn for_program(program: &RedeemNode) -> Result<Self, LimitError> {
        LimitError::check_program(program)?;
        Ok(Self::with_cells(
            program,
            trace::Limits::for_program(program).cells,
        ))
    }

    /// Load the program input into the initial read frame.
    pub fn input(&mut self, input: &Value) -> Result<(), ExecutionError> {
        if self.input_width != 0 || !input.is_of_type(&self.source_ty) {
            return Err(ExecutionError::InputWrongType(self.source_ty.clone()));
        }

        for (i, bit) in input.iter_padded().enumerate() {
            machine::set_bit(&mut self.data, i as u32, bit.into()).map_err(|_| INVALID)?;
        }

        self.input_width = input.padded_len() as u32;
        Ok(())
    }

    /// Execute a program on a machine allocated with [`Self::for_program`].
    pub fn exec<JE: JetEnvironment>(
        &mut self,
        program: &RedeemNode,
        env: &JE,
    ) -> Result<Value, ExecutionError> {
        self.execute(program, env, &mut NoTracker, false)
    }

    /// Execute a program with a tracker such as [`StderrTracker`].
    ///
    /// Allocate the machine with [`Self::for_program`] before calling this method.
    pub fn exec_with_tracker<JE: JetEnvironment, T: ExecTracker>(
        &mut self,
        program: &RedeemNode,
        env: &JE,
        tracker: &mut T,
    ) -> Result<Value, ExecutionError> {
        self.execute(program, env, tracker, true)
    }

    #[cfg(test)]
    pub fn test_exec<JE: JetEnvironment>(
        program: Arc<crate::node::ConstructNode>,
        env: &JE,
    ) -> Result<Value, ExecutionError> {
        let prog = program
            .finalize_types_non_program()
            .expect("finalizing types")
            .finalize(&mut crate::node::SimpleFinalizer::new(None.into_iter()))
            .expect("finalizing");

        Self::for_program(&prog)
            .expect("reasonable bounds")
            .exec(&prog, env)
    }

    pub(crate) fn check_ready(&self, program: &RedeemNode) -> Result<(), ExecutionError> {
        if self.source_ty != program.arrow().source
            || (self.input_width == 0) != self.source_ty.is_empty()
        {
            return Err(ExecutionError::InputWrongType(self.source_ty.clone()));
        }

        LimitError::check_program(program)?;
        Ok(())
    }

    pub(crate) fn execute_arena<JE: JetEnvironment, T: ExecTracker>(
        &mut self,
        program: &RedeemNode,
        arena: &Arena<'_>,
        env: &JE,
        tracker: &mut T,
        tracked: bool,
    ) -> Result<Value, ExecutionError> {
        env.with_run(|run| {
            if tracker.needs_frames() {
                return self.trace(
                    arena,
                    &run,
                    tracker,
                    &mut [],
                    trace::Limits::for_program(program),
                );
            }
            if !tracked {
                return self.run_arena(arena, &run, &mut []);
            }

            let mut mask = vec![0; arena.nodes.len()];
            let result = self.run_arena(arena, &run, &mut mask);

            for (&node, mut flags) in arena.source.iter().zip(mask) {
                // Core records directions only for cases.
                // A successful assertion has exactly one possible direction.
                if flags & admission::VISIT_EXEC != 0 {
                    flags |= match node.inner() {
                        crate::node::Inner::AssertL(..) => admission::VISIT_LEFT,
                        crate::node::Inner::AssertR(..) => admission::VISIT_RIGHT,
                        _ => 0,
                    };
                }
                tracker.visits(node, flags);
            }

            result
        })?
    }

    pub(crate) fn check_coverage<JE: JetEnvironment>(
        program: &RedeemNode,
        env: &JE,
    ) -> Result<(), ExecutionError> {
        let mut machine = Self::for_program(program)?;
        let arena = Arena::new::<JE::Jet>(program, InternalSharing::default())?;
        let mut flags = vec![0; arena.nodes.len()];

        env.with_run(|run| machine.run_arena(&arena, &run, &mut flags))??;
        admission::check_coverage(&arena.nodes, arena.nodes.len(), &flags)
            .map_err(|_| ExecutionError::PruningFailed)
    }

    #[cfg(feature = "bitcoin")]
    pub(crate) fn verify<JE: JetEnvironment>(
        program: &RedeemNode,
        env: &JE,
        script_cmr: Cmr,
        min_cost: u64,
        budget: u64,
    ) -> Result<(), SpendError> {
        if script_cmr != program.cmr() {
            return Err(SpendError::ScriptCmrMismatch);
        }
        if !program.arrow().source.is_unit() || !program.arrow().target.is_unit() {
            return Err(SpendError::InvalidProgram);
        }

        let arena = Arena::spend::<JE::Jet>(program)?;
        let totals = admission::consensus_bounds_profile_into(
            jet::profile::<JE::Jet>(),
            &arena.types,
            &arena.nodes,
            &arena.roots,
            usize::BITS,
            &mut crate::arena::scratch(admission::HIDDEN_BOUNDS, arena.nodes.len())?,
        )
        .map_err(spend_error)?;
        admission::check_consensus_admission(totals, min_cost, budget).map_err(spend_error)?;

        let mut flags = crate::arena::scratch(0, arena.nodes.len())?;
        env.with_run(|run| {
            Self::with_cells(program, totals.cells).trace(
                &arena,
                &run,
                &mut NoTracker,
                &mut flags,
                trace::Limits {
                    cells: totals.cells,
                    frames: totals.frames as usize,
                    cost: totals.cost,
                },
            )
        })
        .map_err(|_| SpendError::InvalidEnvironment)?
        .map_err(SpendError::Execution)?;

        admission::check_coverage(&arena.nodes, arena.nodes.len(), &flags).map_err(spend_error)
    }

    fn with_cells(program: &RedeemNode, cells: u32) -> Self {
        Self {
            data: vec![0; (cells as usize).div_ceil(8)],
            input_width: 0,
            source_ty: program.arrow().source.clone(),
        }
    }

    fn output(&mut self, start: u32, ty: &Final) -> Result<Value, ExecutionError> {
        trace::transfer(&mut self.data, start, start, ty)?;
        let out = frame(start, ty.bit_width() as u32);
        Value::from_padded_bits(&mut frame_iter(&self.data, out), ty).map_err(|_| INVALID)
    }

    fn execute<JE: JetEnvironment, T: ExecTracker>(
        &mut self,
        program: &RedeemNode,
        env: &JE,
        tracker: &mut T,
        tracked: bool,
    ) -> Result<Value, ExecutionError> {
        self.check_ready(program)?;
        let arena = Arena::new::<JE::Jet>(program, InternalSharing::default())?;
        self.execute_arena(program, &arena, env, tracker, tracked)
    }

    fn run_arena(
        &mut self,
        arena: &Arena<'_>,
        run: &Run<'_>,
        mask: &mut [u8],
    ) -> Result<Value, ExecutionError> {
        let profile = match run {
            Run::Core(_) => Profile::Core(false),
            #[cfg(feature = "bitcoin")]
            Run::Bitcoin(_) => Profile::Bitcoin,
            #[cfg(feature = "elements")]
            Run::Elements(_) => Profile::Elements,
        };
        let bounds = arena.bounds(profile)?;
        let count = arena.nodes.len();
        let root = *arena.nodes.last().ok_or(INVALID)?;
        let frame_count = analysis::total_frames(bounds).map_err(|_| INVALID)? as usize;
        let cells = analysis::total_cells(&arena.types, arena.types.len(), root, bounds)
            .map_err(|_| INVALID)?;

        self.data.resize((cells as usize).div_ceil(8), 0);
        let mut reads = vec![frame(0, 0); frame_count];
        let mut writes = vec![frame(0, 0); frame_count];
        let mut stack = vec![machine::CallStep { tag: 0, arg: 0 }; bounds.max_stack as usize];

        macro_rules! execute {
            ($entry:ident $(,$extra:expr)*) => {
                machine::$entry(
                    &arena.types, arena.types.len(), &arena.nodes, &arena.roots, count, (count - 1) as u32,
                    &arena.bits, &arena.words, &mut self.data, &mut reads, &mut writes, &mut stack,
                    u32::MAX $(,$extra)*
                )
            };
        }

        let result = match (run, mask.is_empty()) {
            (Run::Core(_), true) => execute!(exec_into),
            (Run::Core(_), false) => execute!(exec_into_tracked, mask),
            #[cfg(feature = "bitcoin")]
            (Run::Bitcoin(r), true) => execute!(exec_into_bitcoin, r),
            #[cfg(feature = "bitcoin")]
            (Run::Bitcoin(r), false) => execute!(exec_into_bitcoin_tracked, mask, r),
            #[cfg(feature = "elements")]
            (Run::Elements(r), true) => execute!(exec_into_elements, r),
            #[cfg(feature = "elements")]
            (Run::Elements(r), false) => execute!(exec_into_elements_tracked, mask, r),
        };

        let program = arena.source.last().ok_or(INVALID)?;
        match result {
            Ok(out) => self.output(out.start, &program.arrow().target),
            Err(machine::ExecError::JetFailed) => Err(JetFailed.into()),
            // Replay failures to recover the exact entropy or hidden CMR.
            Err(machine::ExecError::FailNode | machine::ExecError::AssertFailed) => {
                // Discard attempted assertions so replay records only taken branches.
                mask.fill(0);
                self.trace(
                    arena,
                    run,
                    &mut NoTracker,
                    mask,
                    trace::Limits::for_program(program),
                )?;
                Err(INVALID)
            }
            Err(_) => Err(INVALID),
        }
    }
}

/// An error evaluating or pruning a Simplicity expression.
#[derive(Debug)]
pub enum ExecutionError {
    /// The input has the wrong type.
    InputWrongType(Arc<Final>),
    /// Execution reached a fail node.
    ReachedFailNode(FailEntropy),
    /// Execution reached a pruned branch.
    ReachedPrunedBranch(Cmr),
    /// Execution exceeded a resource limit.
    LimitExceeded(LimitError),
    /// A jet failed during execution.
    JetFailed(JetFailed),
    /// The program and environment use different jet families.
    JetTypeMismatch,
    /// Pruning could not produce a program that consensus accepts.
    PruningFailed,
}

impl fmt::Display for ExecutionError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::InputWrongType(ty) => write!(f, "Expected input of type: {ty}"),
            Self::ReachedFailNode(entropy) => write!(f, "Execution reached a fail node: {entropy}"),
            Self::ReachedPrunedBranch(hash) => {
                write!(f, "Execution reached a pruned branch: {hash}")
            }
            Self::LimitExceeded(e) => e.fmt(f),
            Self::JetFailed(e) => e.fmt(f),
            Self::JetTypeMismatch => {
                f.write_str("Jet type mismatch between program and execution environment")
            }
            Self::PruningFailed => {
                f.write_str("Pruning could not produce a program which consensus accepts")
            }
        }
    }
}

impl error::Error for ExecutionError {
    fn source(&self) -> Option<&(dyn error::Error + 'static)> {
        match self {
            Self::LimitExceeded(e) => Some(e),
            Self::JetFailed(e) => Some(e),
            _ => None,
        }
    }
}

impl_from!(ExecutionError: LimitError => LimitExceeded, JetFailed => JetFailed);

fn frame(start: u32, len: u32) -> machine::Frame {
    machine::Frame {
        start,
        cursor: start,
        end: start + len,
        _pad: 0,
    }
}

fn frame_iter(data: &[u8], f: machine::Frame) -> FrameIter<'_> {
    if f.cursor < f.end {
        BitIter::byte_slice_window(data, f.cursor as usize, f.end as usize)
    } else {
        BitIter::from([].iter().copied())
    }
}

#[cfg(feature = "bitcoin")]
fn spend_error(error: admission::AdmissionError) -> SpendError {
    use admission::AdmissionError::*;

    match error {
        InvalidDag => SpendError::InvalidProgram,
        ExecMemory => SpendError::ExecMemory,
        ExecBudget => SpendError::ExecBudget,
        Overweight => SpendError::Overweight,
        AntiDos => SpendError::AntiDos,
        InvalidWordSize | Workspace => SpendError::InvalidWorkspace,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::jet::CoreEnv;

    #[test]
    fn regressions() {
        #[cfg(feature = "human_encoding")]
        crate::types::Context::with_context(|ctx| {
            let s = "main := comp (pair (injl (injr unit)) unit) (case (case unit unit) unit)";
            let p = crate::human_encoding::Forest::parse::<crate::jet::Core>(s)
                .unwrap()
                .to_witness_node(&ctx, &std::collections::HashMap::new())
                .unwrap()
                .finalize_pruned(&CoreEnv::new())
                .unwrap();

            BitMachine::for_program(&p)
                .unwrap()
                .exec(&p, &CoreEnv::new())
                .unwrap();
        });

        #[cfg(feature = "elements")]
        {
            let p = RedeemNode::decode::<_, _, crate::jet::Elements>(
                BitIter::from([0xcf, 0xe1, 0x8f, 0xb4, 0x40, 0x28, 0x87, 0x04, 0x00].as_slice()),
                BitIter::from([].as_slice()),
            )
            .unwrap();

            assert_eq!(
                p.cmr().to_string(),
                "0075f5368af7b453c2f7318493df12567bc6d733cf1ebb69a08ce93e1e529956"
            );
            assert_eq!(
                p.amr().to_string(),
                "0ac9baaee94e416c6598a271dfc18d6014f751ac300cfe69eb758c20f26c624b"
            );
            assert_eq!(
                p.ihr().to_string(),
                "61f2cf59bfec55bb6e44cbae71c3ba225f1059f9a5679c0b42a7177daff52b5a"
            );
            assert_eq!(
                BitMachine::for_program(&p)
                    .unwrap()
                    .exec(&p, &crate::jet::elements::ElementsEnv::dummy())
                    .unwrap(),
                Value::unit()
            );
        }

        use crate::node::CoreConstructible as _;
        type N<'b> = Arc<crate::ConstructNode<'b>>;
        crate::types::Context::with_context(|ctx| {
            let mut bomb = N::jet(&ctx, &crate::jet::Core::Ch8);
            for _ in 0..100 {
                bomb = N::pair(&bomb, &bomb).unwrap();
            }

            let _ = bomb.finalize_pruned(&CoreEnv::new());
        });
    }
}
