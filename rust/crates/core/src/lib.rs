//! Pure-Rust core of `rust4simplicity`, written so that its semantics can be
//! extracted to Lean 4 and proved there.
//!
//! Only modules listed in `extractionRoots` (`flake.nix`) are translated by
//! Hax 0.4.2 → Charon → Aeneas. Extracted code is dependency-free,
//! `unsafe`-free, and avoids the Aeneas model limitations documented in
//! `formal/README.md`. Lean proofs live in `proofs/lean/SimplicityCore/`.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

pub mod admission;
pub mod analysis;
pub mod bit_machine;
pub mod merkle;
pub mod node;
pub mod sha256;
#[cfg(test)]
mod test_arena;
pub mod types;

pub mod jets;

pub mod codec;
pub mod infer;
pub mod prune;
