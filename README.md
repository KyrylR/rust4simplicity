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

Both verification tracks use the same [Lean specification](rust/crates/core/proofs/lean/SimplicityCore/Spec).
Choose a package based on what you want to check.

| Package | Use it to | Proof scope |
| --- | --- | --- |
| [Standalone Spec](rust/crates/core/proofs/spec) | Reuse the specification or replay the [paper proofs](rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper) | Mathematical definitions and theorems using only Lean's `Init` |
| [Track A](rust/crates/core/proofs/lean) | Check the Rust engine | Panic freedom and agreement with the specification for the [extraction roots](flake.nix) |
| [Track B](rust/crates/core/proofs/lean-bin) | Check the linked [AArch64 binary](rust/crates/bin-abi) | Selected machine-code functions under their entry conditions |

The formal guide lists [Rust coverage](formal/README.md#3-what-track-a-proves),
[verified binary functions](formal/README.md#4-what-track-b-proves), and
[trust assumptions](formal/README.md#2-trusted-computing-base).

Build the [annotated Simplicity paper](docs/paper/README.md) with `just paper`.
The [five-minute audit](formal/README.md#five-minute-auditor-walkthrough) follows a space bound from the paper to Lean.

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
