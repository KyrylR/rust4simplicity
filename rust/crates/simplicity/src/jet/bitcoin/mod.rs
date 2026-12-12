// SPDX-License-Identifier: MIT OR Apache-2.0

mod environment;
#[cfg(test)]
mod spec_tests;
#[cfg(test)]
mod tests;

pub use environment::{BitcoinEnv, BitcoinTxEnvView};
