# simplicity-core

Dependency-free, `no_std`, `unsafe`-free Rust engine for
[rust4simplicity](https://github.com/KyrylR/rust4simplicity). It decodes, type-checks, analyzes,
prunes, and executes Simplicity programs with Core, Bitcoin, and Elements jets using caller-provided
storage and no allocator.

Use `simplicity-core = "0.1.0"` with Rust 1.88 or later and import it as `simplicity_core`. Building
the crate requires only Rust. For high-level program construction, policies, and transaction
environments, use `rust4simplicity`.

**Verification boundary:** Track A verifies the extracted `simplicity-core` modules in Lean 4
against a shared pure-`Init` specification
([`proofs/spec`](https://github.com/KyrylR/rust4simplicity/tree/main/rust/crates/core/proofs/spec)),
while Track B independently verifies 54 exported and 5 internal AArch64 binary functions via LNSym
without trusting `rustc`, LLVM, or the Rust extractors. See the
[proof guide](https://github.com/KyrylR/rust4simplicity/blob/main/formal/README.md) for TCB
boundaries, theorem coverage, and audit commands.

Licensed under [MIT](LICENSES/MIT.txt) or [Apache-2.0](LICENSES/Apache-2.0.txt),
at your option.
