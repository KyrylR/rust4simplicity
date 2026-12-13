# rust4simplicity

Build, encode, prune, and run [Simplicity](https://simplicity-lang.org/) programs in Rust.
Both crates forbid unsafe Rust and require Rust 1.88 or later.

| Crate | Import as | Use it for |
| --- | --- | --- |
| [`rust4simplicity` 0.10.1](rust/crates/simplicity/README.md) | `simplicity` | Program construction, policies, and Bitcoin or Elements environments |
| [`simplicity-core` 0.1.1](rust/crates/core/README.md) | `simplicity_core` | Dependency-free `no_std` execution with caller-provided storage |

## Quick start

Add the high-level crate to `Cargo.toml`.

```toml
[dependencies]
rust4simplicity = "0.10.1"
```

Keep existing `use simplicity::...` imports. Start with the
[one-byte example](rust/crates/simplicity/README.md#quick-example) or see
[when to use `verify_spend`](rust/crates/simplicity/README.md#execution-and-spend-verification).

## Verification

Track A and Track B check the core engine against the same [Lean 4 specification](rust/crates/core/proofs/lean/SimplicityCore/Spec).
The high-level API, including the [tail-call spend evaluator](rust/crates/simplicity/src/bit_machine/trace.rs),
is outside both tracks.

| Package | What it proves |
| --- | --- |
| [Standalone Spec](rust/crates/core/proofs/spec) | Properties of the language, including [paper proofs](rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper), using only Lean's `Init` |
| [Track A](rust/crates/core/proofs/lean) | Panic freedom and [Rust correctness](formal/README.md#3-what-track-a-proves) for the [extraction roots](flake.nix) |
| [Track B](rust/crates/core/proofs/lean-bin) | Correctness of [selected functions](formal/README.md#4-what-track-b-proves) in the linked [AArch64 binary](rust/crates/bin-abi) under their entry conditions |

Review the [trust assumptions](formal/README.md#2-trusted-computing-base), build the
[annotated paper](docs/paper/README.md) with `just paper`, or follow a space bound to Lean
in the [five-minute audit](formal/README.md#five-minute-auditor-walkthrough).

## Local checks

Run these commands from the repository root on Apple Silicon macOS with Nix.
CI checks both tracks independently on pull requests and pushes to `main`.

```sh
nix develop --command just check        # Rust, Track A, standalone Spec, and proof audits
nix develop --command just bin-check    # Relink the ELF, verify its bytes, and check Track B
nix develop --command just spec-check   # Build and replay the standalone Spec only
nix develop --command just paper-check  # Check links and PDF reproducibility
```

See the [audit commands](formal/README.md#6-reproducing-and-auditing-locally) for extraction,
kernel replay, and hardware co-simulation.

## License

Choose [Apache-2.0](LICENSES/Apache-2.0.txt) or [MIT](LICENSES/MIT.txt).
See the [crate license notes](rust/crates/simplicity/README.md#license) for upstream code and fixtures.
