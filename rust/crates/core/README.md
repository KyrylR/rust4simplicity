# simplicity-core

Decode, type-check, analyze, prune, and execute Simplicity programs with Core, Bitcoin, and
Elements jets. This `no_std` engine uses caller-provided storage, needs no allocator or
dependencies, and forbids unsafe Rust.

With Rust 1.88 or later, add `simplicity-core = "0.1.0"` to `Cargo.toml` and import it as
`simplicity_core`. For program construction, policies, and transaction environments, use
[rust4simplicity](https://github.com/KyrylR/rust4simplicity/tree/main/rust/crates/simplicity).

## Verification

Track A proves panic freedom and agreement with the [Lean specification](https://github.com/KyrylR/rust4simplicity/tree/main/rust/crates/core/proofs/spec)
for the extracted Rust code. Track B uses LNSym to check 59 exported and 6 internal AArch64
functions against the same specification, independently of `rustc`, LLVM, and Rust extraction.
The [proof guide](https://github.com/KyrylR/rust4simplicity/blob/main/formal/README.md)
lists coverage, assumptions, and audit commands.

Licensed under [MIT](LICENSES/MIT.txt) or [Apache-2.0](LICENSES/Apache-2.0.txt), at your option.
