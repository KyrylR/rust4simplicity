# rust4simplicity

Build, encode, prune, and run [Simplicity](https://simplicity-lang.org/) programs in safe Rust.
Choose a crate based on how you want to manage memory and interact with transactions.

| Crate | Import as | Use it for |
| --- | --- | --- |
| [`rust4simplicity` 0.10.0](rust/crates/simplicity/README.md) | `simplicity` | High-level program construction, policies, and Bitcoin and Elements environments |
| [`simplicity-core` 0.1.0](rust/crates/core/README.md) | `simplicity_core` | A dependency-free, `no_std` engine that uses caller-provided storage |

Both crates forbid unsafe Rust. Lean 4 proofs cover the extracted core and selected AArch64
functions. The high-level API, including the [tail-call spend evaluator](rust/crates/simplicity/src/bit_machine/trace.rs),
is outside the proofs.

## Quick start

With Rust 1.88 or later, add this dependency to `Cargo.toml`.

```toml
[dependencies]
rust4simplicity = "0.10.0"
```

Keep existing `use simplicity::...` imports. Start with the
[one-byte example](rust/crates/simplicity/README.md#quick-example) or see
[when to use `verify_spend`](rust/crates/simplicity/README.md#execution-and-spend-verification).

## Verification

Build the [annotated Simplicity paper](docs/paper/README.md) with `just paper`.
The [five-minute audit](formal/README.md#five-minute-auditor-walkthrough) follows a space bound from the paper to Lean.

Both tracks use the same [Lean specification](rust/crates/core/proofs/lean/SimplicityCore/Spec).
The [formal guide](formal/README.md#2-trusted-computing-base) explains what each proof assumes.

| Package | What it checks |
| --- | --- |
| [Standalone Spec](rust/crates/core/proofs/spec) | Builds and replays `SimplicityCore.Spec` with Lean 4.31 and only `Init`, including [`Spec/Paper/`](rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper) (O'Connor's paper Theorems 2.2, B.1, C.1, C.2 and corollaries). Downstream projects can use it without extraction tools or proof libraries. |
| [Track A](rust/crates/core/proofs/lean) | Proves panic freedom and agreement with the specification for Rust extracted via Hax, Charon, and Aeneas. [`flake.nix`](flake.nix) lists the extraction roots. |
| [Track B](rust/crates/core/proofs/lean-bin) | Uses LNSym and Lean 4.35 to verify 59 exported and 6 internal functions in the linked [AArch64 binary](rust/crates/bin-abi). These proofs cover 2,909 instructions independently of the Rust compiler and extractors. |

### Track A coverage

- All 16 Bit Machine combinators and all jets in each profile, including the 368 Core jets
  shared by Bitcoin (428 total) and Elements (471 total).
- SHA-256, the five Merkle roots (TMR, CMR, IMR, IHR, AMR), secp256k1 arithmetic, and BIP-340
  signature verification.
- Wire codecs, type inference, program assembly, static bounds, maximal sharing, consensus
  admission, visit tracking, and full-program pruning across Core, Bitcoin, and Elements.

## Local checks

Run these commands from the repository root on Apple Silicon macOS with Nix.
CI runs the Track A and Track B checks independently on pull requests and pushes to `main`.

```sh
nix develop --command just check       # Rust, Track A, standalone Spec, and proof audits
nix develop --command just bin-check   # Relink the ELF, verify its bytes, and check Track B
nix develop --command just spec-check  # Build and replay the standalone Spec alone
```

See the [audit commands](formal/README.md#6-reproducing-and-auditing-locally) for extraction,
kernel replay, and hardware co-simulation.

## License

Choose [Apache-2.0](LICENSES/Apache-2.0.txt) or [MIT](LICENSES/MIT.txt).
See the [crate license notes](rust/crates/simplicity/README.md#license) for upstream code and fixtures.
