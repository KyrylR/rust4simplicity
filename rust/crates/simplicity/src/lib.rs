// SPDX-License-Identifier: MIT OR Apache-2.0

//! Safe Rust API for building, encoding, pruning, and executing Simplicity programs.
//!
//! This crate adapts the CC0 API of `rust-simplicity` 0.10.0 (`2ed747435aae3702167828fd6d4f109751b44cf2`) to the Lean-verified `simplicity-core` engine.
//! The Lean proofs do not cover the high-level adapters, policies or tail-call spend evaluator.
//! Use the network environment's `verify_spend` for consensus checks.
//!
//! # Nodes
//!
//! * [`ConstructNode`] represents a program under construction within a [`types::Context`].
//! * [`CommitNode`] represents a complete program whose witness and disconnect nodes are unpopulated.
//! * [`RedeemNode`] represents a pruned, canonically encoded program embedded on-chain.
//!
//! # Build and encode a unit program
//!
//! ```rust
//! use std::sync::Arc;
//!
//! use simplicity::{ConstructNode, node::CoreConstructible, types::Context, write_to_vec};
//!
//! let program = Context::with_context(|ctx| {
//!     Arc::<ConstructNode>::unit(&ctx).finalize_types().unwrap()
//! });
//! let encoded = write_to_vec(|writer| program.encode_without_witness(writer));
//! assert!(!encoded.is_empty());
//! ```

#![forbid(unsafe_code)]
#![allow(clippy::bool_assert_comparison, clippy::map_clone)]

#[cfg(feature = "bitcoin")]
pub extern crate bitcoin;
pub extern crate byteorder;
#[cfg(feature = "elements")]
pub extern crate elements;
pub extern crate ghost_cell;
pub extern crate hashes;
pub extern crate hex;
#[cfg(feature = "serde")]
pub extern crate serde;

#[macro_use]
mod macros;

mod analysis;
mod arena;
mod bit_encoding;
pub mod bit_machine;
pub mod dag;
#[cfg(feature = "human_encoding")]
pub mod human_encoding;
pub mod jet;
mod merkle;
pub mod node;
#[cfg(feature = "elements")]
pub mod policy;
#[cfg(feature = "serde")]
pub mod serializers;
pub mod types;
mod value;

use std::fmt;

// Enable the JavaScript randomness backend for the transaction dependencies.
#[cfg(all(
    target_arch = "wasm32",
    target_os = "unknown",
    target_vendor = "unknown"
))]
use getrandom as _;

#[cfg(feature = "base64")]
pub use bitcoin::base64;

pub use crate::analysis::{Cost, NodeBounds};
pub use crate::bit_encoding::{
    BitCollector, BitIter, BitWriter, CloseError as BitIterCloseError, EarlyEndOfStreamError,
    decode, encode, u2, write_to_vec,
};
pub use crate::bit_machine::BitMachine;
pub use crate::encode::{encode_natural, encode_value, encode_witness};
pub use crate::merkle::{
    FailEntropy, HasCmr,
    amr::Amr,
    cmr::Cmr,
    ihr::{Ihr, Imr},
    tmr::Tmr,
};
pub use crate::node::{CommitNode, ConstructNode, Hiding, RedeemNode};
#[cfg(feature = "elements")]
pub use crate::policy::{
    Policy, Preimage32, Satisfier, SimplicityKey, ToXOnlyPubkey, Translator, sighash,
};
pub use crate::value::{Value, ValueRef, Word};

#[cfg(feature = "bitcoin")]
define_error! {
    /// Failure to validate a transaction spend.
    pub enum SpendError {
        /// The selected jet family is incompatible or execution failed.
        Execution(bit_machine::ExecutionError),
        ;
        /// The program does not commit to the supplied tapleaf.
        ScriptCmrMismatch = "program commitment differs from tapleaf",
        /// The program is not a well-typed, canonically shared unit-to-unit expression.
        InvalidProgram = "invalid spend program",
        /// The input index, UTXOs or taproot path are invalid.
        InvalidEnvironment = "invalid transaction environment",
        /// The program requires more cells than consensus permits.
        ExecMemory = "program exceeds the consensus memory limit",
        /// The program exceeds the available weight budget.
        ExecBudget = "program cost exceeds the spend budget",
        /// The program cost must strictly exceed the minimum.
        Overweight = "program cost does not exceed the minimum",
        /// At least one live node or case branch was never executed.
        AntiDos = "incomplete branch coverage",
        /// The evaluator could not compute the required bounds.
        InvalidWorkspace = "invalid admission workspace or word size",
    }
}

define_error! {
    /// A program could not be decoded from its bits.
    pub enum DecodeError {
        /// The decoder rejected the bitstream.
        Decode(decode::Error),
        /// Type checking failed.
        Type(types::Error),
        ;
        /// A disconnect node lacked its right child at redemption.
        DisconnectRedeemTime = "disconnect node had one child (redeem time); must have two",
    }
}

define_error! {
    /// A program or witness could not be parsed from a string.
    pub enum ParseError {
        /// The decoded bytes contain an invalid program.
        Decode(DecodeError),
        /// The string contains invalid Base64.
        #[cfg(feature = "base64")]
        Base64(base64::DecodeError),
        /// The string contains invalid hexadecimal data.
        Hex(hex::error::DecodeVariableLengthBytesError),
    }
}

define_error! {
    /// Type checking or pruning failed during finalization.
    pub enum FinalizeError {
        /// Execution failed.
        Execution(bit_machine::ExecutionError),
        /// Type checking failed.
        Type(types::Error),
        ;
        /// A disconnect node lacked its right child at redemption.
        DisconnectRedeemTime = "disconnect node had one child (redeem time); must have two",
    }
}

/// An error resolving a Simplicity jet.
#[non_exhaustive]
#[derive(Debug)]
pub enum Error {
    /// The jet name is unknown.
    InvalidJetName(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::InvalidJetName(s) => write!(f, "unknown jet `{s}`"),
        }
    }
}

impl std::error::Error for Error {}

/// Return the tapleaf version for Simplicity programs.
#[cfg(feature = "elements")]
pub fn leaf_version() -> elements::taproot::LeafVersion {
    elements::taproot::LeafVersion::from_u8(0xbe).expect("constant leaf version")
}
