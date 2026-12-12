// SPDX-License-Identifier: MIT OR Apache-2.0

//! Bit Machine Tracker

use std::collections::HashSet;

use crate::node::Inner;
use crate::{Ihr, RedeemNode, Value};

/// Write frame of a terminal (childless) Simplicity program node.
#[derive(Debug, Clone)]
pub enum NodeOutput<'m> {
    /// Non-terminal node, which has no output.
    NonTerminal,
    /// Node was a jet which failed, i.e. aborted the program.
    JetFailed,
    /// Node succeeded. This is its output frame.
    Success(super::FrameIter<'m>),
}

/// An object which can be used to introspect the execution of the Bit Machine.
///
/// Implement [`PruneTracker`] (or embed [`SetTracker`]) to pass recorded branches
/// to [`RedeemNode::prune_with_tracker`].
pub trait ExecTracker {
    /// Opt into the core visit mask when no per-node frame snapshots are needed.
    #[doc(hidden)]
    fn needs_frames(&self) -> bool {
        true
    }
    #[doc(hidden)]
    fn visits(&mut self, _node: &RedeemNode, _mask: u8) {}

    /// Called immediately after a node executes, before its children (pre-order).
    ///
    /// Receives the visited `node`, its read-frame `input`, and its [`NodeOutput`].
    fn visit_node(&mut self, _node: &RedeemNode, _input: super::FrameIter, _output: NodeOutput) {}
}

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
        use simplicity_core::admission::{VISIT_EXEC, VISIT_LEFT, VISIT_RIGHT};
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

    fn visit_node(&mut self, node: &RedeemNode, mut input: super::FrameIter, _output: NodeOutput) {
        match (node.inner(), input.next()) {
            (Inner::AssertL(..) | Inner::Case(..), Some(false)) => {
                self.left.insert(node.ihr());
            }
            (Inner::AssertR(..) | Inner::Case(..), Some(true)) => {
                self.right.insert(node.ihr());
            }
            _ => {}
        }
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

/// Tracker that does not do anything (noop).
#[derive(Copy, Clone, Debug)]
pub struct NoTracker;

impl ExecTracker for NoTracker {
    fn needs_frames(&self) -> bool {
        false
    }
}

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
    fn visit_node(&mut self, node: &RedeemNode, input: super::FrameIter, output: NodeOutput) {
        let input_val = Value::from_padded_bits(&mut input.clone(), &node.arrow().source)
            .expect("input from bit machine will always be well-formed");
        eprintln!(
            "[{:4}] exec {:10} {}",
            self.exec_count,
            node.inner(),
            node.arrow()
        );
        eprintln!("       input {input_val}");
        match output.clone() {
            NodeOutput::NonTerminal => {}
            NodeOutput::JetFailed => eprintln!("    JET FAILED"),
            NodeOutput::Success(mut output) => {
                let output_val = Value::from_padded_bits(&mut output, &node.arrow().target)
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
