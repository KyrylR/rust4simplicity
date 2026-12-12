# rust4simplicity

Safe Rust implementation of [Simplicity](https://simplicity-lang.org/) built on a
Lean 4-verified, `no_std`, zero-dependency, `unsafe`-free core engine.

- **`rust4simplicity` `0.10.0`** (imported as `simplicity`) — safe Rust API for constructing,
  encoding, pruning, and executing Simplicity programs, policies, and Bitcoin/Elements transactions.
  The high-level API — including its tail-call spend evaluator
  ([`trace.rs`](rust/crates/simplicity/src/bit_machine/trace.rs)) — is outside the Lean extraction
  boundary.
- **`simplicity-core` `0.1.0`** (imported as `simplicity_core`) — `no_std`, zero-allocation engine
  formally verified against a single pure-`Init` Lean 4 specification. Authoritative extraction
  roots live in [`flake.nix`](flake.nix).

## Quick Start

Add `rust4simplicity` to `Cargo.toml` (Rust 1.88+):

```toml
[dependencies]
rust4simplicity = "0.10.0"
```

Keep existing `simplicity` imports (e.g. `use simplicity::BitMachine;`). See
[`rust/crates/simplicity/README.md`](rust/crates/simplicity/README.md) for compatibility notes,
feature flags, and `BitMachine::exec` vs. `verify_spend`.

## Verification Tracks

All proofs share one pure-`Init` specification (`SimplicityCore/Spec/`). `just verify-hygiene`
checks in a fresh Lean environment that `SimplicityCore.Spec` reaches every Spec module and imports
only Spec and `Init`.

- **Standalone Spec** ([`rust/crates/core/proofs/spec`](rust/crates/core/proofs/spec)) —
  zero-dependency Lean 4 (`v4.31.0`) package exposing `SimplicityCore.Spec` directly for downstream
  consumers (e.g. `simplicity2lean`) without Aeneas, Hax, Mathlib, or LNSym.
- **Track A (source)** ([`rust/crates/core/proofs/lean`](rust/crates/core/proofs/lean)) —
  extracts `simplicity-core` via [Hax](https://github.com/cryspen/hax),
  [Charon](https://github.com/AeneasVerif/charon), and
  [Aeneas](https://github.com/AeneasVerif/aeneas) into Lean 4 (`v4.31.0`) and proves panic freedom
  and functional refinement.
- **Track B (AArch64 binary)** ([`rust/crates/core/proofs/lean-bin`](rust/crates/core/proofs/lean-bin)) —
  links [`rust/crates/bin-abi`](rust/crates/bin-abi) for `aarch64-unknown-none-softfloat` into a
  relocation-free ELF and proves **54 exported `r4s_*` + 5 internal `simplicity_core` functions**
  (2,611 instructions) with [LNSym](https://github.com/leanprover/LNSym), Lean 4 (`v4.35.0`), and
  `leanchecker`, removing `rustc`, LLVM, Charon, and Aeneas from the TCB of those symbols.

### Verified Scope

- **Core engine & jets (Track A):** SHA-256 (`hash_bytes`, `bip340_tag`), all 16 Bit Machine
  combinators, static bounds, `node_push_core_jet`, and **368/368 Core, 428/428 Bitcoin (+60), and
  471/471 Elements (+103) jets (100%)** — permitting overlapping/unaligned buffers, preserving
  untouched bits, and leaving memory unchanged on failure.
- **Merkle roots:** **TMR** commits to a type; **CMR** commits to program structure (hiding witness
  values and `disconnect` right children); **IMR** adds witness values, witness target types, and
  `disconnect` right children; **IHR** finalizes IMR with source/target TMRs for maximal-sharing
  deduplication; and **AMR** commits to every node's combinator, full type annotations, and witness
  values.
- **Cryptography:** secp256k1 field and scalar arithmetic with kernel-checked Pratt primality
  certificates for `p` and `n`, Fermat inversion, canonical square roots, SWU curve membership,
  Strauss multi-scalar multiplication, and BIP-340 / `check_sig_verify` soundness.
- **Codecs, inference, admission, and pruning:** byte-exact wire roundtrips and program assembly
  for Core, Bitcoin, and Elements; exact 32-pass maximal-sharing check; consensus tail-call bound
  arithmetic and visit-tracking erasure; and verified full-program pruning for **Core** programs
  (`prune_core_program_into`, alongside generic wire/witness helpers).

See [`formal/README.md`](formal/README.md) for TCB boundaries, theorem details, arithmetic
hardenings, and Track B symbol coverage.

## Layout

| Path | Contents |
| --- | --- |
| [`rust/crates/core`](rust/crates/core) | `simplicity-core` `0.1.0`: `no_std`, zero-dep, `unsafe`-free Rust engine |
| [`rust/crates/simplicity`](rust/crates/simplicity) | `rust4simplicity` `0.10.0` (import as `simplicity`): safe Rust API (outside extraction) |
| [`rust/crates/core/proofs/spec`](rust/crates/core/proofs/spec) | Standalone zero-dependency Lake package for `SimplicityCore.Spec` |
| [`rust/crates/core/proofs/lean`](rust/crates/core/proofs/lean) | Track A Lake project: `Spec/`, generated `Extraction/`, handwritten `Verification/` |
| [`rust/crates/bin-abi`](rust/crates/bin-abi) | C-ABI wrappers linked into Track B's bare-metal AArch64 ELF |
| [`rust/crates/core/proofs/lean-bin`](rust/crates/core/proofs/lean-bin) | Track B Lake project: LNSym AArch64 machine-code proofs |
| [`flake.nix`](flake.nix) | Nix dev shell, `hax-lean` wrapper, and authoritative extraction root list |
| [`formal/README.md`](formal/README.md) | Architecture, TCB comparison, theorem boundaries, and audit guide |

## Usage

On Apple Silicon macOS with Nix (CI runs `check` and `bin-check` on PRs and `main`):

```sh
nix develop --command just check       # Track A: rust-check, lean, spec-check, verify-hygiene
nix develop --command just spec-check  # Standalone pure-Init Spec build + leanchecker replay
nix develop --command just bin-check   # Track B: link ELF, bin-sync, LNSym proofs, audit
nix develop --command just lean        # Track A: re-extract and build Lean only
nix develop --command just bin-cosim   # Track B (AArch64 host): co-simulate LNSym patches
```

`just verify-hygiene` checks for Aeneas errors, runs a Lean kernel audit over every constant in
`SimplicityCore` (forbidding `axiom`, `opaque`, `sorryAx`, `unsafe`/`partial`, `native_decide`,
`bv_decide`, `decide +native`, `debug.skipKernelTC`, and any axiom outside `[propext,
Classical.choice, Quot.sound]`), enforces `Spec/` isolation, checks for orphan `.lean` modules, and
replays `SimplicityCore` through external `leanchecker`.

## License

Licensed under either of [Apache-2.0](LICENSES/Apache-2.0.txt) or
[MIT](LICENSES/MIT.txt), at your option.
