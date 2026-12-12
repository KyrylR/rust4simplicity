# simplicity-core

Decode, type-check, analyze, and execute Simplicity programs with Core, Bitcoin, and Elements
jets. The engine uses caller-provided storage, needs no allocator or dependencies, and forbids
unsafe Rust. It also supports end-to-end pruning of Core programs.

Add `simplicity-core = "0.1.0"` to your dependencies and import it as `simplicity_core`.
The crate supports `no_std` and requires only Rust 1.88 or later. For program construction,
policies, and transaction environments, use
[rust4simplicity](https://github.com/KyrylR/rust4simplicity/tree/main/rust/crates/simplicity).

## Verification

Both tracks use the [same Lean specification](https://github.com/KyrylR/rust4simplicity/tree/main/rust/crates/core/proofs/spec).

- **Track A** proves panic freedom and functional correctness for the extracted Rust code.
- **Track B** checks 54 exported and 5 internal AArch64 functions directly against the
  specification using LNSym. These proofs are independent of `rustc`, LLVM, and Rust extraction.

See the [proof guide](https://github.com/KyrylR/rust4simplicity/blob/main/formal/README.md)
for assumptions, theorem coverage, and audit commands.

Licensed under [MIT](LICENSES/MIT.txt) or [Apache-2.0](LICENSES/Apache-2.0.txt), at your option.
