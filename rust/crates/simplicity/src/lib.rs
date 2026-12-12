// SPDX-License-Identifier: MIT OR Apache-2.0

//! Safe Rust bindings for Simplicity programs.
//!
//! This crate adapts the CC0 Rust API of rust-simplicity 0.10.0
//! (2ed747435aae3702167828fd6d4f109751b44cf2) to simplicity-core.
//! Use the network environment’s `verify_spend` for consensus checks.
//!
//! # Nodes
//!
//! * [`ConstructNode`] represents a program under construction within a [`types::Context`].
//! * [`CommitNode`] represents a complete program whose witness and disconnect nodes are unpopulated.
//! * [`RedeemNode`] represents a pruned, canonically encoded program embedded on-chain.
//!
//! # Quick Start
//!
//! ```rust
//! use simplicity::node::CoreConstructible;
//! use simplicity::types::Context;
//! use simplicity::ConstructNode;
//! use std::sync::Arc;
//!
//! // Create a trivial Simplicity program
//! let program = Context::with_context(|ctx| {
//!     let construct = Arc::<ConstructNode>::unit(&ctx);
//!     construct.finalize_types().unwrap()
//! });
//!
//! // Encode the program to bytes
//! let encoded: Vec<u8> = simplicity::write_to_vec(|w| {
//!     program.encode_without_witness(w)
//! });
//! ```

#![forbid(unsafe_code)]
#![allow(clippy::bool_assert_comparison, clippy::map_clone)]

// Enable the JavaScript randomness backend for the transaction dependencies.
#[cfg(all(
    target_arch = "wasm32",
    target_os = "unknown",
    target_vendor = "unknown"
))]
use getrandom as _;

#[cfg(feature = "bitcoin")]
pub extern crate bitcoin;
#[cfg(feature = "elements")]
pub extern crate elements;
#[cfg(feature = "serde")]
pub extern crate serde;

/// Re-export of base64 crate
#[cfg(feature = "base64")]
pub use bitcoin::base64;
/// Re-export of byteorder crate
pub extern crate byteorder;
/// Re-export of ghost_cell crate
pub extern crate ghost_cell;
/// Re-export of hashes crate
pub extern crate hashes;
/// Re-export of hex crate
pub extern crate hex;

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

use std::fmt;

/// Return the version of Simplicity leaves inside a tap tree.
#[cfg(feature = "elements")]
pub fn leaf_version() -> elements::taproot::LeafVersion {
    elements::taproot::LeafVersion::from_u8(0xbe).expect("constant leaf version")
}

macro_rules! define_error {
    (
        $(#[doc = $doc:literal])*
        pub enum $name:ident {
            $(
                $(#[doc = $vdoc:literal])*
                $(#[cfg($cfg:meta)])*
                $variant:ident($ty:ty),
            )*
            $(; $(#[doc = $udoc:literal])* $uvar:ident = $umsg:literal, )*
        }
    ) => {
        $(#[doc = $doc])*
        #[non_exhaustive]
        #[derive(Debug)]
        pub enum $name {
            $( $(#[doc = $vdoc])* $(#[cfg($cfg)])* $variant($ty), )*
            $( $(#[doc = $udoc])* $uvar, )*
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
                match self {
                    $( $(#[cfg($cfg)])* Self::$variant(e) => fmt::Display::fmt(e, f), )*
                    $( Self::$uvar => f.write_str($umsg), )*
                }
            }
        }

        impl std::error::Error for $name {
            fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
                match self {
                    $( $(#[cfg($cfg)])* Self::$variant(e) => Some(e), )*
                    $( Self::$uvar => None, )*
                }
            }
        }
    };
}

#[cfg(feature = "bitcoin")]
define_error! {
    /// Failure to validate a transaction spend.
    pub enum SpendError {
        /// The selected jet family is incompatible or execution failed.
        Execution(bit_machine::ExecutionError),
        ;
        /// The program does not commit to the supplied tapleaf.
        ScriptCmrMismatch = "program commitment differs from tapleaf",
        ;
        /// The program is not a well-typed, canonically shared unit-to-unit expression.
        InvalidProgram = "invalid spend program",
        ;
        /// The input index, UTXOs or taproot path are invalid.
        InvalidEnvironment = "invalid transaction environment",
        ;
        /// The program requires more cells than consensus permits.
        ExecMemory = "program exceeds the consensus memory limit",
        ;
        /// The program exceeds the available weight budget.
        ExecBudget = "program cost exceeds the spend budget",
        ;
        /// The program cost must strictly exceed the minimum.
        Overweight = "program cost does not exceed the minimum",
        ;
        /// At least one live node or case branch was never executed.
        AntiDos = "incomplete branch coverage",
        ;
        /// The evaluator could not compute the required bounds.
        InvalidWorkspace = "invalid admission workspace or word size",
    }
}

define_error! {
    /// Error decoding a program from the bit encoding.
    pub enum DecodeError {
        /// Decoder error
        Decode(decode::Error),
        /// Type-checking error
        Type(types::Error),
        ;
        /// A disconnect node was *not* populated at redeem time
        DisconnectRedeemTime = "disconnect node had one child (redeem time); must have two",
    }
}

define_error! {
    /// Error parsing a program or witness (decoding it from a string encoding).
    pub enum ParseError {
        /// Bit-encoding error.
        Decode(DecodeError),
        /// Base64 decoding error
        #[cfg(feature = "base64")]
        Base64(base64::DecodeError),
        /// Hex decoding error
        Hex(hex::error::DecodeVariableLengthBytesError),
    }
}

define_error! {
    /// Error finalizing a program (i.e. typechecking and pruning).
    pub enum FinalizeError {
        /// Execution error
        Execution(bit_machine::ExecutionError),
        /// Type-checking error
        Type(types::Error),
        ;
        /// A disconnect node was *not* populated at redeem time
        DisconnectRedeemTime = "disconnect node had one child (redeem time); must have two",
    }
}

/// Error type for simplicity
#[non_exhaustive]
#[derive(Debug)]
pub enum Error {
    /// Tried to parse a jet but the name wasn't recognized
    InvalidJetName(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::InvalidJetName(s) => write!(f, "unknown jet `{}`", s),
        }
    }
}

impl std::error::Error for Error {}
