// SPDX-License-Identifier: MIT OR Apache-2.0

//! Simplicity Execution
//!
//! Ordinary execution uses the core Bit Machine. Spend verification and frame
//! callbacks share a tail-call evaluator with explicit cell and frame bounds.

mod limits;
#[cfg(test)]
pub(crate) mod parity;
mod trace;
mod tracker;

use std::sync::Arc;
use std::{error, fmt};

use crate::arena::Arena;
use crate::dag::{InternalSharing, SharingTracker};
#[cfg(feature = "bitcoin")]
use crate::jet;
use crate::jet::{JetEnvironment, JetFailed, Run};
use crate::node::RedeemNode;
use crate::types::Final;
use crate::{BitIter, Cmr, FailEntropy, Value};
use simplicity_core::{admission, bit_machine as machine};

pub use self::limits::LimitError;
pub use self::tracker::{
    ExecTracker, NoTracker, NodeOutput, PruneTracker, SetTracker, StderrTracker,
};
#[cfg(feature = "bitcoin")]
pub use crate::SpendError;

/// An iterator over the contents of a read or write frame which yields bits.
pub type FrameIter<'a> = BitIter<core::iter::Copied<core::slice::Iter<'a, u8>>>;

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

pub(crate) const INVALID: ExecutionError = ExecutionError::LimitExceeded(LimitError::InvalidBounds);

/// An execution context for a Simplicity program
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

    /// Add a read frame with some given value in it, as input to the program.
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

    /// Execute the given `program` on the Bit Machine, using the given environment.
    ///
    /// ## Precondition
    ///
    /// The Bit Machine is constructed via [`Self::for_program()`] to ensure enough space.
    pub fn exec<JE: JetEnvironment>(
        &mut self,
        program: &RedeemNode,
        env: &JE,
    ) -> Result<Value, ExecutionError> {
        self.execute(
            program,
            env,
            &mut NoTracker,
            false,
            InternalSharing::default(),
        )
        .map(|(value, _)| value)
    }

    /// Execute the given `program` on the Bit Machine, using the given environment and tracker.
    ///
    /// See [`crate::bit_machine::StderrTracker`] as an example tracker.
    ///
    /// ## Precondition
    ///
    /// The Bit Machine is constructed via [`Self::for_program()`] to ensure enough space.
    pub fn exec_with_tracker<JE: JetEnvironment, T: ExecTracker>(
        &mut self,
        program: &RedeemNode,
        env: &JE,
        tracker: &mut T,
    ) -> Result<Value, ExecutionError> {
        self.execute(program, env, tracker, true, InternalSharing::default())
            .map(|(value, _)| value)
    }

    // A case and its pruned assertion can share an IHR. Execute the original
    // graph for callers and the wire representatives when building a prune mask.
    pub(crate) fn execute<'a, JE: JetEnvironment, T: ExecTracker>(
        &mut self,
        program: &'a RedeemNode,
        env: &JE,
        tracker: &mut T,
        tracked: bool,
        sharing: impl SharingTracker<&'a RedeemNode>,
    ) -> Result<(Value, Arena<'a>), ExecutionError> {
        if self.source_ty != program.arrow().source
            || (self.input_width == 0) != self.source_ty.is_empty()
        {
            return Err(ExecutionError::InputWrongType(self.source_ty.clone()));
        }
        LimitError::check_program(program)?;
        let arena = Arena::new::<JE::Jet>(program, sharing)?;
        let value = env.with_run(|run| {
            if tracker.needs_frames() {
                return self.trace(
                    &arena,
                    &run,
                    tracker,
                    &mut [],
                    trace::Limits::for_program(program),
                );
            }
            let mut mask = vec![0; if tracked { arena.nodes.len() } else { 0 }];
            let result = self.run_arena(&arena, &run, &mut mask);
            for (&node, mut flags) in arena.source.iter().zip(mask) {
                // Core records directions for cases only. An assertion which
                // reached its child has exactly one possible direction.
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
        })??;
        Ok((value, arena))
    }

    fn run_arena(
        &mut self,
        a: &Arena<'_>,
        run: &Run<'_>,
        mask: &mut [u8],
    ) -> Result<Value, ExecutionError> {
        use simplicity_core::codec::Profile;
        let profile = match run {
            Run::Core(_) => Profile::Core(false),
            #[cfg(feature = "bitcoin")]
            Run::Bitcoin(_) => Profile::Bitcoin,
            #[cfg(feature = "elements")]
            Run::Elements(_) => Profile::Elements,
        };
        let bounds = a.bounds(profile)?;
        let count = a.nodes.len();
        let root = *a.nodes.last().ok_or(INVALID)?;
        let n = simplicity_core::analysis::total_frames(bounds).map_err(|_| INVALID)? as usize;
        let cells = simplicity_core::analysis::total_cells(&a.types, a.types.len(), root, bounds)
            .map_err(|_| INVALID)?;
        self.data.resize((cells as usize).div_ceil(8), 0);
        let (mut reads, mut writes) = (vec![frame(0, 0); n], vec![frame(0, 0); n]);
        let mut stack = vec![machine::CallStep { tag: 0, arg: 0 }; bounds.max_stack as usize];
        macro_rules! execute {
            ($entry:ident $(,$extra:expr)*) => {
                machine::$entry(
                    &a.types, a.types.len(), &a.nodes, &a.roots, count, (count - 1) as u32,
                    &a.bits, &a.words, &mut self.data, &mut reads, &mut writes, &mut stack,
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
        let program = a.source.last().ok_or(INVALID)?;
        match result {
            Ok(out) => self.output(out.start, &program.arrow().target),
            Err(machine::ExecError::JetFailed) => Err(JetFailed.into()),
            // Replay only fail/assert errors to recover the exact entropy or hidden CMR.
            Err(machine::ExecError::FailNode | machine::ExecError::AssertFailed) => {
                // The engine marks attempted assertions. Replay records only taken branches.
                mask.fill(0);
                self.trace(
                    a,
                    run,
                    &mut NoTracker,
                    mask,
                    trace::Limits::for_program(program),
                )
                .and(Err(INVALID))
            }
            Err(_) => Err(INVALID),
        }
    }

    pub(crate) fn check_coverage<JE: JetEnvironment>(
        program: &RedeemNode,
        env: &JE,
    ) -> Result<(), ExecutionError> {
        let mut machine = Self::for_program(program)?;
        let a = Arena::new::<JE::Jet>(program, InternalSharing::default())?;
        let mut flags = vec![0; a.nodes.len()];
        env.with_run(|run| machine.run_arena(&a, &run, &mut flags))??;
        admission::check_coverage(&a.nodes, a.nodes.len(), &flags)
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
        let a = Arena::spend::<JE::Jet>(program)?;
        let totals = admission::consensus_bounds_profile_into(
            jet::profile::<JE::Jet>(),
            &a.types,
            &a.nodes,
            &a.roots,
            usize::BITS,
            &mut crate::arena::scratch(admission::HIDDEN_BOUNDS, a.nodes.len())?,
        )
        .map_err(spend_error)?;
        admission::check_consensus_admission(totals, min_cost, budget).map_err(spend_error)?;

        let mut flags = crate::arena::scratch(0, a.nodes.len())?;
        env.with_run(|run| {
            Self::with_cells(program, totals.cells).trace(
                &a,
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
        admission::check_coverage(&a.nodes, a.nodes.len(), &flags).map_err(spend_error)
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

/// An error evaluating or pruning a Simplicity expression.
#[derive(Debug)]
pub enum ExecutionError {
    /// Provided input is of wrong type
    InputWrongType(Arc<Final>),
    /// Reached a fail node
    ReachedFailNode(FailEntropy),
    /// Reached a pruned branch
    ReachedPrunedBranch(Cmr),
    /// Exceeded some program limit
    LimitExceeded(LimitError),
    /// Jet failed during execution
    JetFailed(JetFailed),
    /// Jet type mismatch between program and execution environment
    JetTypeMismatch,
    /// Pruning could not produce a program which consensus accepts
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

impl From<LimitError> for ExecutionError {
    fn from(e: LimitError) -> Self {
        Self::LimitExceeded(e)
    }
}

impl From<JetFailed> for ExecutionError {
    fn from(e: JetFailed) -> Self {
        Self::JetFailed(e)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::jet::CoreEnv;

    #[test]
    #[cfg(feature = "human_encoding")]
    fn set_tracker_cursor_regression() {
        use crate::human_encoding::Forest;
        use std::collections::HashMap;

        crate::types::Context::with_context(|ctx| {
            let s = "main := comp (pair (injl (injr unit)) unit) (case (case unit unit) unit)";
            let program = Forest::parse::<crate::jet::Core>(s)
                .expect("parse")
                .to_witness_node(&ctx, &HashMap::new())
                .expect("main root")
                .finalize_pruned(&CoreEnv::new())
                .expect("finalize and prune");
            BitMachine::for_program(&program)
                .expect("for_program")
                .exec(&program, &CoreEnv::new())
                .expect("pruned execution should succeed");
        });
    }

    #[test]
    #[cfg(feature = "elements")]
    fn crash_regression1() {
        let prog_bytes: &[u8] = &[0xcf, 0xe1, 0x8f, 0xb4, 0x40, 0x28, 0x87, 0x04, 0x00];
        let prog = RedeemNode::decode::<_, _, crate::jet::Elements>(
            BitIter::from(prog_bytes),
            BitIter::from(&[][..]),
        )
        .expect("decode");
        assert_eq!(
            prog.cmr().to_string(),
            "0075f5368af7b453c2f7318493df12567bc6d733cf1ebb69a08ce93e1e529956"
        );
        assert_eq!(
            prog.amr().to_string(),
            "0ac9baaee94e416c6598a271dfc18d6014f751ac300cfe69eb758c20f26c624b"
        );
        assert_eq!(
            prog.ihr().to_string(),
            "61f2cf59bfec55bb6e44cbae71c3ba225f1059f9a5679c0b42a7177daff52b5a"
        );
        let res = BitMachine::for_program(&prog)
            .expect("program has reasonable bounds")
            .exec(&prog, &crate::jet::elements::ElementsEnv::dummy());
        assert_eq!(res.unwrap(), Value::unit());
    }

    #[test]
    fn crash_regression2() {
        use crate::node::CoreConstructible as _;
        type Node<'brand> = Arc<crate::ConstructNode<'brand>>;

        crate::types::Context::with_context(|ctx| {
            let mut bomb = Node::jet(&ctx, &crate::jet::Core::Ch8);
            for _ in 0..100 {
                bomb = Node::pair(&bomb, &bomb).unwrap();
            }
            let _ = bomb.finalize_pruned(&CoreEnv::new());
        });
    }
}
