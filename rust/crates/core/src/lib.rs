//! Pure Rust implementation of Simplicity with semantics extracted to Lean 4.
//!
//! Hax, Charon and Aeneas translate the modules listed in `extractionRoots` in `flake.nix`.
//! The core uses no dependencies, heap allocation or unsafe code.
//! See `formal/README.md` for extraction constraints and `proofs/lean/SimplicityCore/` for the proofs.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

// Propagate errors without extracting `Try` or `FromResidual`.
// An explicit `Ok` binding preserves its name in Lean, while `_` discards the result.
// Use a comma to map the error or `=>` to replace it.
macro_rules! checked {
    ($ok:ident: $call:expr) => {
        match $call {
            Ok($ok) => $ok,
            Err(e) => return Err(e),
        }
    };
    (_: $call:expr, $map:path) => {
        if let Err(e) = $call {
            return Err($map(e));
        }
    };
    ($ok:ident: $call:expr, $map:path) => {
        match $call {
            Ok($ok) => $ok,
            Err(e) => return Err($map(e)),
        }
    };
    ($ok:ident: $call:expr => $error:expr) => {
        match $call {
            Ok($ok) => $ok,
            Err(_) => return Err($error),
        }
    };
    ($call:expr $(, $map:path)?) => {
        checked!(value: $call $(, $map)?)
    };
    ($call:expr => $error:expr) => {
        checked!(value: $call => $error)
    };
}

// Lean proofs split on named constants such as `OP_PAIR`.
// A native integer `match` extracts literal patterns and loses those names.
macro_rules! match_tag {
    ($value:expr; $($first:ident $(| $other:ident)* => $arm:expr,)+ _ => $default:expr $(,)?) => {{
        let tag = $value;
        $(
            if tag == $first $(|| tag == $other)* { $arm } else
        )+
        { $default }
    }};
}

pub mod admission;
pub mod analysis;
pub mod bit_machine;
pub mod codec;
pub mod infer;
pub mod jets;
pub mod merkle;
pub mod node;
pub mod prune;
pub mod sha256;
pub mod types;

#[cfg(test)]
mod test_arena;
