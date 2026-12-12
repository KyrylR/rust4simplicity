# simplicity-core

The `no_std` engine for [rust4simplicity](https://github.com/KyrylR/rust4simplicity)
decodes, type-checks and executes Simplicity programs with Core, Bitcoin and
Elements jets. It uses caller-provided storage, requires no allocator or
dependencies, and forbids unsafe Rust.

Use `simplicity-core = "0.1.0"` with Rust 1.88 or later and import it as
`simplicity_core`. For program construction and transaction environments,
use the higher-level `rust4simplicity` crate.

The [proof guide](https://github.com/KyrylR/rust4simplicity/blob/main/formal/README.md)
describes the Lean 4 specification, extraction and verification results.
Building the crate requires only Rust.

Licensed under [MIT](LICENSES/MIT.txt) or [Apache-2.0](LICENSES/Apache-2.0.txt),
at your option.
