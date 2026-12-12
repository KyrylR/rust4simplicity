// SPDX-License-Identifier: MIT OR Apache-2.0

mod environment;
#[cfg(test)]
mod tests;

pub use environment::{ElementsEnv, ElementsTxEnvView, ElementsUtxo};

/// An Elements environment with a shared transaction.
pub type ElementsTxEnv = ElementsEnv<std::sync::Arc<elements::Transaction>>;
