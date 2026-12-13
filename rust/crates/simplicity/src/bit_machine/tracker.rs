// SPDX-License-Identifier: MIT OR Apache-2.0

//! Observe frame contents or record the branches taken during execution.

use std::collections::HashSet;

use simplicity_core::admission::{VISIT_EXEC, VISIT_LEFT, VISIT_RIGHT};

use super::FrameIter;
use crate::{Ihr, RedeemNode, Value, node::Inner};

/// What the Bit Machine reports to an observer at a node.
#[derive(Debug, Clone)]
pub enum NodeOutput<'m> {
    /// Branches and constant words expose no output frame.
    NonTerminal,
    /// A jet failed and aborted the program.
    JetFailed,
    /// The output frame of a successful identity, unit, witness or jet.
    Success(FrameIter<'m>),
}

/// Observe a Bit Machine execution.
///
/// Implement [`PruneTracker`] or embed [`SetTracker`] to pass branch history to [`RedeemNode::prune_with_tracker`].
pub trait ExecTracker {
    /// Return false to request visit masks instead of per-node frame snapshots.
    #[doc(hidden)]
    fn needs_frames(&self) -> bool {
        true
    }

    #[doc(hidden)]
    fn visits(&mut self, _node: &RedeemNode, _mask: u8) {}

    /// Observe a node's input and output before visiting its children.
    fn visit_node(&mut self, _node: &RedeemNode, _input: FrameIter, _output: NodeOutput) {}
}

/// Branch history used to prune a program after execution.
pub trait PruneTracker: ExecTracker {
    /// Returns true if the left branch of the `Case` node with IHR `ihr` was taken.
    fn contains_left(&self, ihr: Ihr) -> bool;

    /// Returns true if the right branch of the `Case` node with IHR `ihr` was taken.
    fn contains_right(&self, ihr: Ihr) -> bool;
}

/// Tracker of executed left and right branches for each case node.
#[derive(Clone, Debug, Default)]
pub struct SetTracker {
    left: HashSet<Ihr>,
    right: HashSet<Ihr>,
}

impl ExecTracker for SetTracker {
    fn needs_frames(&self) -> bool {
        false
    }

    fn visits(&mut self, node: &RedeemNode, mask: u8) {
        if mask & VISIT_EXEC == 0 {
            return;
        }

        if mask & VISIT_LEFT != 0 {
            self.left.insert(node.ihr());
        }
        if mask & VISIT_RIGHT != 0 {
            self.right.insert(node.ihr());
        }
    }

    fn visit_node(&mut self, node: &RedeemNode, mut input: FrameIter, _output: NodeOutput) {
        let branch = match (node.inner(), input.next()) {
            (Inner::AssertL(..) | Inner::Case(..), Some(false)) => VISIT_LEFT,
            (Inner::AssertR(..) | Inner::Case(..), Some(true)) => VISIT_RIGHT,
            _ => return,
        };
        self.visits(node, VISIT_EXEC | branch);
    }
}

impl PruneTracker for SetTracker {
    fn contains_left(&self, ihr: Ihr) -> bool {
        self.left.contains(&ihr)
    }

    fn contains_right(&self, ihr: Ihr) -> bool {
        self.right.contains(&ihr)
    }
}

/// Run without collecting visits or frames.
#[derive(Copy, Clone, Debug)]
pub struct NoTracker;

impl ExecTracker for NoTracker {
    fn needs_frames(&self) -> bool {
        false
    }
}

/// Log execution and pruning decisions to standard error.
#[derive(Clone, Debug, Default)]
pub struct StderrTracker {
    exec_count: usize,
    inner: SetTracker,
}

impl StderrTracker {
    /// Constructs a new empty [`StderrTracker`], ready for use.
    pub fn new() -> Self {
        Self::default()
    }

    fn log_prune(kept: bool, side: &str, ihr: Ihr) -> bool {
        if !kept {
            eprintln!("Pruning unexecuted {side} child of IHR {ihr}");
        }
        kept
    }
}

impl ExecTracker for StderrTracker {
    fn visit_node(&mut self, node: &RedeemNode, input: FrameIter, output: NodeOutput) {
        let input_val = Value::from_padded_bits(&mut input.clone(), &node.arrow().source)
            .expect("input from bit machine will always be well-formed");
        eprintln!(
            "[{:4}] exec {:10} {}",
            self.exec_count,
            node.inner(),
            node.arrow()
        );
        eprintln!("       input {input_val}");

        match &output {
            NodeOutput::NonTerminal => {}
            NodeOutput::JetFailed => eprintln!("    JET FAILED"),
            NodeOutput::Success(bits) => {
                let output_val = Value::from_padded_bits(&mut bits.clone(), &node.arrow().target)
                    .expect("output from bit machine will always be well-formed");
                eprintln!("       output {output_val}");
            }
        }
        if let Inner::AssertL(_, cmr) = node.inner() {
            eprintln!("      [debug] assertL CMR {cmr}");
        }

        self.inner.visit_node(node, input, output);
        self.exec_count += 1;
        eprintln!();
    }
}

impl PruneTracker for StderrTracker {
    fn contains_left(&self, ihr: Ihr) -> bool {
        Self::log_prune(self.inner.contains_left(ihr), "left", ihr)
    }

    fn contains_right(&self, ihr: Ihr) -> bool {
        Self::log_prune(self.inner.contains_right(ihr), "right", ihr)
    }
}
