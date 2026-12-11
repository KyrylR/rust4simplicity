# rust4simplicity

The [`rust4simplicity`](rust/crates/simplicity) crate provides a safe Rust API
for [Simplicity](https://simplicity-lang.org/). Its dependency-free, `no_std`
engine, [`simplicity-core`](rust/crates/core), is formally verified in Lean 4
against a single pure-`Init` mathematical specification (`SimplicityCore/Spec/`).

## Verification Tracks

Both tracks compile the same `SimplicityCore/Spec/` sources.
`just verify-hygiene` loads `SimplicityCore.Spec` in a fresh Lean environment
and checks that it reaches every Spec module and imports only Spec and `Init`.

- **Track A (source)** uses [Hax](https://github.com/cryspen/hax),
  [Charon](https://github.com/AeneasVerif/charon) and
  [Aeneas](https://github.com/AeneasVerif/aeneas) to extract Rust into
  Lean 4 (`v4.31.0`) and prove panic freedom and functional refinement.
- **Track B (AArch64 binary)** links the `aarch64-unknown-none-softfloat`
  build into a bare-metal ELF. [LNSym](https://github.com/leanprover/LNSym)
  and Lean 4 (`v4.35.0`) verify the linked instructions against the shared
  specification. `leanchecker` replays the proofs. For the verified functions,
  the proofs require no trust in `rustc`, LLVM, Charon or Aeneas.

CI runs both checks on pull requests and pushes to `main`.

## Layout

| Path | Contents |
| --- | --- |
| `rust/crates/core` | `simplicity-core`: `no_std`, zero-dep, `unsafe`-free Rust (`sha256`, `merkle`, `types`, `node`, `analysis`, `jets`, `bit_machine`, `codec`, `infer`, `admission`, `prune`) |
| `rust/crates/simplicity` | `rust4simplicity` 0.10.0 (import as `simplicity`), a safe Rust API for programs, jets, execution and policy. The API layer is outside the extraction boundary. |
| `rust/crates/core/proofs/lean` | Lean 4 project: pure-`Init` `Spec/`, generated `Extraction/`, handwritten `Verification/` |
| `rust/crates/bin-abi` | `extern "C"` forwarders linked into the bare-metal AArch64 ELF of Track B |
| `rust/crates/core/proofs/lean-bin` | Track B Lean project: LNSym proofs about that ELF's machine code |
| `flake.nix` | Dev shell and the `hax-lean` extraction wrapper |
| `formal/README.md` | Toolchain pins, Track A vs. Track B TCB boundaries, and deliberate arithmetic hardenings |

The pure-`Init` `SimplicityCore/Spec/` covers Simplicity types (`Ty`), 256-bit
digests (`Digest`), 16-combinator typed terms and constructive completeness
(`Term`), SHA-256 (`SHA256`), all 4 Merkle roots (`MerkleRoot`), partial
denotational semantics & delegation elimination (`Semantics`), Bit Machine
operational semantics & 16-combinator translation soundness (`BitMachine`,
`Translate`), static cell/frame/cost bounds soundness (`StaticAnalysis`), and
the typed Core, Bitcoin and Elements jet catalogs and their semantics
(`Jets/Core`, `Jets/Word`, `Jets/Window`, `Jets/Ctx8`, `Jets/Secp256k1Arith`,
`Jets/Secp256k1Curve`, `Jets/Tx`, `Jets/Bitcoin`, `Jets/ElementsTx` and
`Jets/Elements`). The shared `Codec` specification defines positive integers,
prefix-free jet codes, compact values and canonical wire DAGs.
`Admission` specifies consensus bounds, coverage and maximal sharing.
`Prune` specifies case rewrites and structural witness projection.

**Bit Machine verification covers 368 / 368 Core, 428 / 428 Bitcoin and
471 / 471 Elements jets (100%).** Bitcoin adds 60 jets to Core and Elements
adds 103. Track A proves panic freedom and functional refinement against
the typed specification, including transaction and Taproot preparation,
Elements issuance, confidential values and fees. It also verifies
SHA-256 hashing (`hash_bytes` and `bip340_tag`) and all 16 combinators.

Re-encoding a successfully decoded DAG reproduces every input byte, including
padding, for both Core selectors and the Bitcoin and Elements wire profiles.
With the standard Core workspace, successful assembly gives a typed node
arena, unique type indices and exact witness and word payloads.
`assemble_bitcoin_program_into_sound` and `assemble_elements_program_into_sound`
connect assembly to typed execution for a well-formed run with checked jet
types and sufficient resources.

Within the DAG limit, given valid wire references and enough workspace,
the 32-pass sharing check succeeds if and only if all identity digests are
distinct. Lean verifies the tail-call bounds used for consensus admission.
Tracking visits preserves execution.
Successful program pruning preserves the root CMR and produces a canonical,
maximally shared program that replays with full coverage.
The [proof guide](formal/README.md#wire-programs-and-execution)
describes the execution conditions and a complete one-byte example.

For secp256k1, Lean proves that decompression returns the requested parity,
the SWU map always lands on the curve, and the exact Strauss schedule
computes the group sum. Acceptance by either signature jet implies the
BIP-340 Schnorr equation with canonical inputs and an even nonce point.
Lean checks primality certificates for the field modulus and group order,
proves Fermat inversion for both, and proves that the field square-root
jet returns the specified root exactly for squares.

The checked constructor
`jets::core::node_push_core_jet` validates the structural arrow and selects
the CMR by ID. Direct jet execution in all three profiles allows overlapping
input and output ranges. Success preserves every bit outside the output.
Failure leaves the entire buffer unchanged.
The extraction roots are `simplicity_core::{sha256, merkle, types, node,
analysis, bit_machine, jets, jets::tx, jets::bitcoin, jets::elements, codec,
infer, admission, prune}`.

## Usage

Add `rust4simplicity = "0.10.0"` to `[dependencies]` and keep imports such as
`use simplicity::BitMachine;`. Both crates support Rust 1.88 or later.

On Apple Silicon macOS with Nix:

```sh
nix develop --command just check   # fmt, build, test, clippy, doc, extract, lake build, hygiene
nix develop --command just lean     # re-extract and build the Lean project only
nix develop --command just bin-check  # Track B: link the ELF, check sync, prove, audit
nix develop --command just bin-cosim  # Track B, AArch64 only: co-simulate the LNSym patches
```

`just verify-hygiene` fails on Aeneas errors, runs a Lean kernel audit over
every constant in `SimplicityCore` (forbidding `axiom`, `opaque`, `sorryAx`,
`Lean.ofReduceBool`, and any axiom outside `[propext, Classical.choice, Quot.sound]`),
checks `Spec/` isolation, and verifies that every non-template `.lean` file is
imported and checked.

## License

Licensed under either of [Apache-2.0](LICENSES/Apache-2.0.txt) or
[MIT](LICENSES/MIT.txt), at your option.
