# Formal verification guide

Track A checks the Rust source of `simplicity-core`. Track B checks selected functions in a
linked AArch64 binary. Both use the same standalone Lean specification.

## Five-minute auditor walkthrough

1. **Read the claim (1 minute).** Open the [theorem index](../docs/paper/README.md#theorem-index)
   or build the PDF with `just paper`. Theorem C.2 bounds cell usage throughout execution
   with tail composition optimization.
2. **Check the hypotheses (2 minutes).** In [`tco_cellBound_correct`](../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailBounds.lean#L232),
   find the core restriction `t.IsCore`, the initial two frames and the arbitrary visited state
   `u`. Compare [`tcoTotalCells`](../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailBounds.lean#L30)
   with Figure 5. It adds the input and output widths to the larger temporary bound.
3. **Trace the boundary (2 minutes).** [`tcoTotalCells_admission`](../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailBounds.lean#L265)
   relates admission accounting to the clipped bound. Check the [trust assumptions](#2-trusted-computing-base)
   to see why this proof stops short of verifying the [high-level spend evaluator](../rust/crates/simplicity/src/bit_machine/trace.rs).

For independent kernel replay, run `just spec-check` after [local setup](#6-reproducing-and-auditing-locally).

## 1. Packages and source layout

Paths starting with `proofs/` are relative to [`rust/crates/core`](../rust/crates/core). All three checks treat warnings as errors.

| Lake package | Directory | Lean | Dependencies | Check |
| --- | --- | --- | --- | --- |
| `simplicity-spec` | [`proofs/spec`](../rust/crates/core/proofs/spec) | 4.31.0 | Only `Init` | `just spec-check` |
| `simplicity-core` (Track A) | [`proofs/lean`](../rust/crates/core/proofs/lean) | 4.31.0 | Hax, Aeneas, Mathlib | `just check` |
| `simplicity-bin` (Track B) | [`proofs/lean-bin`](../rust/crates/core/proofs/lean-bin) | 4.35.0 | Patched LNSym | `just bin-check` |

The standalone and Track B packages set `srcDir = "../lean"` to share the specification
under [`proofs/lean/SimplicityCore/`](../rust/crates/core/proofs/lean/SimplicityCore).

| Directory | Role |
| --- | --- |
| [`Spec/`](../rust/crates/core/proofs/lean/SimplicityCore/Spec) | Mathematical definitions and proofs using only Lean's `Init` |
| [`Extraction/`](../rust/crates/core/proofs/lean/SimplicityCore/Extraction) | Committed `hax-lean` output. CI fails if regeneration changes it. |
| [`Assumptions/`](../rust/crates/core/proofs/lean/SimplicityCore/Assumptions) | Hax creates `FunsExternal.lean` once. It adds no definitions or axioms. |
| [`Verification/`](../rust/crates/core/proofs/lean/SimplicityCore/Verification) | Handwritten proofs relating the extracted code to the specification |

### Toolchain pins

| Component | Source of truth |
| --- | --- |
| Nixpkgs | [`flake.lock`](../flake.lock) |
| Hax 0.4.2 (hash-checked) & extraction roots | [`flake.nix`](../flake.nix) |
| Rust nightly & components | [`rust/rust-toolchain.toml`](../rust/rust-toolchain.toml) |
| Charon, Aeneas, Track A Lean, `hax-lean-lib` | [`rust/hax.toml`](../rust/hax.toml) |
| Lake manifests | [Standalone Spec](../rust/crates/core/proofs/spec/lake-manifest.json), [Track A](../rust/crates/core/proofs/lean/lake-manifest.json), [Track B](../rust/crates/core/proofs/lean-bin/lake-manifest.json) |
| Track B target, codegen flags, linker script | [`justfile`](../justfile) (`bin-build`), [`rust/crates/bin-abi/link.ld`](../rust/crates/bin-abi/link.ld) |

The `hax-lean` wrapper keys its Miri sysroot by nightly and platform, clears compiler and
extractor overrides, selects the roots in `flake.nix`, and passes `-abort-on-error` to Aeneas.
Run `cargo hax tools show` from `rust/` to inspect the active versions.

## 2. Trusted computing base

All three packages trust the Lean kernel and the specification's account of the language.
`leanchecker` independently replays compiled declarations. The standalone Spec needs only
Lean and makes no claim about an implementation.

- **Track A** relies on Hax, Charon, Aeneas, and `CoreModels` to represent Rust faithfully.
  Applying a source proof to a binary also requires trusting `rustc`, LLVM, and the linker.
- **Track B** starts from instruction bytes, independently of the compiler and Rust extractors.
  It trusts LNSym's AArch64 semantics and [four patches](../rust/crates/core/proofs/lean-bin/patches),
  the [ELF reader](../rust/crates/core/proofs/lean-bin/Tools/extract_elf.py), and a loader and caller
  that meet the [entry conditions](#4-what-track-b-proves).

**Boundary.** The [high-level crate](../rust/crates/simplicity) and its [tail-call spend evaluator](../rust/crates/simplicity/src/bit_machine/trace.rs)
are outside both tracks. Track B covers only the [listed symbols](#4-what-track-b-proves).
Full analysis traversal and `bit_machine::exec_into` have source proofs only.

**Audits.** Both tracks reject local axioms and opaque declarations. Only `propext`,
`Classical.choice`, and `Quot.sound` may be reachable, excluding `sorryAx` and native decision
axioms. Source lints flag forbidden constructs such as `debug.skipKernelTC`. Track A also rejects
unsafe or partial declarations and checks in a fresh environment that `SimplicityCore.Spec` imports
all Spec modules and nothing outside Spec and `Init`.

**Aeneas limitations.** The [pinned revision](../rust/crates/core/proofs/lean/lake-manifest.json)
treats [unchecked slice access](https://github.com/cryspen/aeneas/blob/6852e6474ec508930acba4df79977b3483a10d10/backends/lean/Aeneas/Std/Slice.lean#L367)
and [character iterator collection](https://github.com/cryspen/aeneas/blob/6852e6474ec508930acba4df79977b3483a10d10/backends/lean/Aeneas/Std/StringIter.lean#L17)
as opaque and returns an undefined-operation error for
[unchecked indexing](https://github.com/cryspen/aeneas/blob/6852e6474ec508930acba4df79977b3483a10d10/backends/lean/Aeneas/Std/Slice.lean#L590).
The extracted core avoids these operations.

## 3. What Track A proves

### Shared specification

The standalone package also builds these [`Spec/`](../rust/crates/core/proofs/lean/SimplicityCore/Spec) results.

| Module | Result |
| --- | --- |
| `Term.lean` | Constructive completeness for the nine core combinators (`simplicity_completeness`) |
| `Semantics.lean` | Assertion pruning (`eval_assertl_sound`, `eval_assertr_sound`), delegation elimination (`eval_elimDisconnect`), and CMR preservation (`cmr_disconnect_swap`) |
| `MerkleRoot.lean` | TMR, CMR, IMR, IHR, and AMR, including `imr_eq_cmr_of_isCore`. CMR ignores witness values and the right child of `disconnect`. |
| `Translate.lean` | Bit Machine translation for all 16 combinators (`translate_correct`, `translate_never_crashes`) |
| `StaticAnalysis.lean` | `cellBound_correct`, `frameBound_correct`, `costBound_correct`, `program_cellBound_correct`, and `program_frameBound_correct` |
| `Codec.lean` | Natural and compact value roundtrips and prefix-free Core jet codes |
| `Admission.lean` | Tail-call bounds, sharing, and coverage conditions |
| `Prune.lean` | `prune_preserves_cmr` and `prune_preserves_eval_on_trace` |
| [`Paper/`](../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper) | Adders, examples, and tail composition correctness and cell bounds. See the [theorem index](../docs/paper/README.md#theorem-index). |

### Engine, jets, and cryptography

The [refinement proofs](../rust/crates/core/proofs/lean/SimplicityCore/Verification) distinguish
panic freedom from agreement with the specification. For example, `exec_core_jet_total`
covers unknown IDs and invalid ranges. `exec_core_jet_refines` describes a known jet with
valid buffers.

- **Engine.** SHA-256 (`hash_bytes`, `bip340_tag`), all five Merkle roots, type and node arenas,
  static analysis, and all 16 combinators. `node_push_core_jet`, `node_push_bitcoin_jet`, and
  `node_push_elements_jet` check the arrow and bind a jet ID to its catalog CMR. Generic
  `node_push_jet` relies on the caller for that correspondence.
- **Jet catalogs.** Bitcoin (428 jets) and Elements (471) each include all 368 Core jets.
  `NetworkJets.lean` checks arrows, widths, costs, and CMRs for both networks.
  Direct execution permits overlapping, unaligned ranges and preserves bits outside the
  output. A jet returning `JetError::Failed` leaves all cells unchanged.
- **Transaction environments.** `BitcoinExecution.lean` and `ElementsCache.lean` cover preparation.
  `ElementsFees.lean` covers fee totals modulo `2^64`. For well-formed runs,
  `exec_into_bitcoin_refines_eval` and `exec_into_elements_refines_eval` relate the Bit Machine
  to evaluation in the corresponding environment.
- **secp256k1 arithmetic (IDs 324–341).** `JetsSecp256k1Arith.lean` covers field and scalar
  operations, Pratt certificates for the primes `p` and `n`, Fermat inversion, and square roots.
- **Curve and signature jets (IDs 342–367).** See `JetsSecp256k1Curve.lean` for execution
  and `Secp256k1Group.lean` for the connection to Mathlib's elliptic curve group.
  In `Secp256k1Ecmult.lean`, `ecmult_correct` proves multi-scalar multiplication.
  `bip0340Verify_sound` and `checkSigVerify_sound` show that acceptance implies the Schnorr
  equation `s • G + (n - e) • P = R`, canonical input ranges, and even y-coordinates for P and R.

### Wire programs and execution

- **Decoding.** `decode_profile_sound` and `decode_wire_dag_sound` check topological order,
  hidden children, and canonical depth-first postorder. `profile_roundtrip` and
  `wire_dag_roundtrip` recover the original bytes, including padding.
- **Payloads.** `word_cmr_refines` and `hash_compact_value_and_materialize_refines` relate
  unaligned words and compact witnesses to their hashes and padded Bit Machine cells.
- **Assembly.** `decode_core_arena_sound` and `decode_and_build_arena_sound` establish
  well-typed arenas and payloads (`WfTyArena`, `WfNodeArena`, `PayloadsWf`). The inference
  result concerns concrete types. Most-general substitutions are outside its scope.
- **Execution.** `decode_core_exec_sound`, `assemble_bitcoin_program_into_sound`, and
  `assemble_elements_program_into_sound` establish agreement with `Simplicity.eval` given
  valid inputs, unsaturated cost, and enough memory and fuel. In `InferIdentity.lean`,
  `decode_infer_bounds_exec_nonvacuous` demonstrates the chain without assumptions for
  the one-byte identity program `0x20` (cost 100, fuel 6).

### Admission, tracking, and pruning

- **Maximal sharing.** `check_maximal_sharing_into_iff` and `verify_wire_sharing_into_iff`
  characterize the 32-pass radix check by pairwise distinct live IHRs and domain-separated
  hidden CMRs. This comparison needs no collision-resistance assumption.
- **Admission.** `consensus_bounds_into_refines`, `consensus_bounds_profile_into_refines`,
  `check_consensus_admission_refines`, and `consensus_fuel` cover tail-call space and cost
  calculations, memory and budget limits, minimum cost, and fuel. In `Spec/Admission.lean`,
  `fold_cost` relates the cost calculation to saturated `costBound`.
- **Tail calls.** Admission uses consensus tail-call accounting. The extracted Bit Machine
  (`bit_machine::exec_into`) runs **without tail-call optimization**. For core terms,
  `Spec/Paper/TailComposition.lean` and `Spec/Paper/TailBounds.lean` prove Theorems C.1–C.2
  and relate the cell bound to `fold` and `totals`.
- **Tracking.** `exec_into_tracked_erases` shows that recording visits preserves execution.
  With a zeroed mask, `check_coverage_on_trace` requires visits to every node and both branches
  of every case.
- **Pruning.** `hide_refines`, `prune_wire_dag_into_sound`, and
  `project_witness_value_into_refines` cover generic operations. For **Core, Bitcoin, and
  Elements** programs, `prune_core_program_into_sound`, `prune_bitcoin_program_into_sound`,
  `prune_elements_program_into_sound`, and `StrictFor.checked` establish an unchanged root CMR,
  canonical maximal sharing, and full coverage on replay.

## 4. What Track B proves

The [linked program](../rust/crates/core/proofs/lean-bin/SimplicityBin/Program/Sha256.lean)
contains **59 exports and 6 internal functions**. The proofs cover all 2,909 instructions
in `[0x10000, 0x12d74)`. They use individual programs for 26 exports and `text_program`
for the remaining 33 and all internal functions. The 672 bytes of `.rodata` at `0x20000`
hold SHA-256 round constants, six Merkle IVs, and secp256k1 constants.

| [Proof modules](../rust/crates/core/proofs/lean-bin/SimplicityBin) | Exports + internal | Operations |
| --- | ---: | --- |
| `Sha256Prims`, `Sha256Round` | 7 + 0 | `ch`, `maj`, `bsig0`, `bsig1`, `ssig0`, `ssig1`, `round` |
| `Sha256Compress`, `Sha256CompressLemmas` | 1 + 0 | `compress` with a 16-word ring buffer (3,586 steps) |
| `CompressInto` | 0 + 2 | `compress_2x32_into`, `compress_half_into` |
| `Merkle` | 8 + 0 | `compress_2x32`, `compress_half`, `tmr_sum`, `tmr_prod`, `cmr_comp`, `cmr_injl`, `ihr_finalize`, `amr_comp` |
| `Types` | 3 + 2 | `ty_bit_width`, `ty_pad_left`, `ty_pad_right` on `#[repr(C)]` `TyEntry` slices, including both internal padding helpers |
| `CoreJets` | 11 + 0 | `verify`, 32-bit addition, full addition, equality, AND, OR, XOR, choice, majority, SHA-256 IV and block against `CoreJet.eval` |
| `BitMachinePrims` | 5 + 1 | `get_bit`, `set_bit`, `is_consensus_cost_valid`, `total_frames`, `total_cells`, internal `analysis::total_cells` |
| `Secp256k1Arith` | 9 + 0 | Field and scalar normalization, negation, addition and zero tests, plus field parity |
| `Secp256k1Mul` | 2 + 0 | Field multiplication and squaring |
| `Secp256k1ScalarRows`, `Secp256k1ScalarKernel`, `Secp256k1ScalarMul` | 4 + 1 | Scalar multiplication and squaring, `fe_multiply_beta`, `scalar_multiply_lambda`, internal `secp256k1_arith::scalar_multiply` |
| `Secp256k1Curve`, `Secp256k1Rescale` | 5 + 0 | `gej_is_infinity`, `gej_negate`, `ge_is_on_curve`, `gej_double`, `gej_rescale` |
| `Secp256k1Add` | 4 + 0 | `gej_add`, `gej_add_ge`, `gej_equiv`, `gej_ge_equiv` |

`Merkle` checks `bl` composition and the IVs in `.rodata`. The type proofs cover valid inputs,
bad indices, invalid tags and children, and non-sums. Field and scalar arithmetic covers all
256-bit inputs. Curve proofs share caller-frame lemmas in `Secp256k1Calls`.

The [entry conditions](../rust/crates/core/proofs/lean-bin/SimplicityBin/Abi.lean) require code
at its linked address, an aligned stack, and no pending LNSym error. Memory proofs specify
buffer sizes and separation from the stack and immutable image.

Each export returns to `x30` with the specified result and no LNSym error. The proofs also
establish register preservation and bound memory writes. The `*_pre_satisfiable` witnesses
show that callers can meet the entry conditions. `Secp256k1Add.lean` checks `all_branches`.
`ByteMem.lean` replaces LNSym lemmas that depend on `bv_decide` axioms with kernel-checked proofs.

### From Rust to instruction bytes

1. [`bin-abi`](../rust/crates/bin-abi) adapts pointers, lengths, and register returns to the
   core API. Its `Linked` implementation calls proved symbols. The wrappers and
   `#[cfg(not(hax))]` helpers are outside Track A extraction.
2. `just bin-build` compiles a static library for `aarch64-unknown-none-softfloat`.
   `rust-lld` and the [linker script](../rust/crates/bin-abi/link.ld) produce the relocation-free
   `rust/target/bin-abi/simplicity-bin-abi.elf`. The flags in the [justfile](../justfile)
   reserve `x18`, keep exported functions distinct, avoid unsupported `ccmp` fusion,
   and keep 96-byte infinity stores inline.
3. [`Tools/extract_elf.py`](../rust/crates/core/proofs/lean-bin/Tools/extract_elf.py) checks
   sections, segments, and symbols. It requires read/execute `.text`, read-only `.rodata`,
   and exact function coverage of `.text`. It rejects use of `x18`, SIMD/FP, and SVE registers.
4. `just bin-sync` compares the freshly extracted program with the committed Lean file.
   After an intentional binary change, run `just bin-extract`. Proofs that reference
   intermediate program counters may need updates.

The [LNSym patches](../rust/crates/core/proofs/lean-bin/patches) add immediate `EXTR`/`ROR`
(`0001`), fix a linter warning (`0002`), extend scalar instruction and zero-register handling
and the co-simulation harness (`0003`), and add `UMADDL`/`UMULL` (`0004`).
`just bin-cosim` checks random and directed cases against AArch64 hardware.

## 5. Arithmetic and safety differences from upstream

- **Space.** [Static analysis](../rust/crates/core/src/analysis.rs) uses checked addition for
  cell, frame, and stack bounds and returns `AnalysisError::Overflow` on overflow. Upstream
  `NodeBounds::comp` and `NodeBounds::disconnect` use unchecked `usize` addition.
- **Widths and cost.** Type widths are bounded by `types::MAX_CELLS` (`2^31 - 1`). Cost
  saturates at `u32::MAX`. Upstream `Cost::of_type` casts a `usize` width to `u32` first.
- **Consensus.** [Admission](../rust/crates/core/src/admission.rs) follows the C implementation.
  Cell and frame counts saturate. Word counts wrap modulo `2^32`, by which point the cell
  count exceeds the admission limit of 5,242,880.
- **Memory.** Both Rust crates forbid unsafe code. The high-level API zero-pads absent sum
  payloads in returned values and observed frames. Upstream uses `simplicity-sys` and leaves
  padding unspecified.

## 6. Reproducing and auditing locally

Run `nix develop` at the repository root on Apple Silicon macOS. Allow time for the first
build to download dependencies and Mathlib's compiled modules.

| Command | Purpose |
| --- | --- |
| `just check` | Run `rust-check`, `lean`, `spec-check`, and `verify-hygiene` in order |
| `just rust-check` | Check formatting, build the workspace, run tests and doctests, and deny Clippy and rustdoc warnings |
| `just extract` | Regenerate the committed Rust extraction with `hax-lean` |
| `just lean` | Run extraction, fetch Mathlib's cache, and build Track A with `--wfail` |
| `just spec-check` | Build the standalone Spec with `--wfail` and replay `SimplicityCore.Spec` with `leanchecker` |
| `just verify-hygiene` | Audit Aeneas logs, axioms, orphan modules and Spec isolation, replay Track A, and lint sources |
| `just bin-check` | Check ELF bytes, patch LNSym, build and replay Track B, run audits and lints, and require a clean tree |
| `just bin-extract` | Relink the ELF and regenerate `SimplicityBin/Program/Sha256.lean` |
| `just bin-cosim` | Run directed AArch64 cases and 200 random tests per instruction class by default |
| `just paper-check` | Check Lean links, excerpts, and local Markdown links, then compare two warning-free PDFs with `.#paper` |

For quick edits, run `lake build --wfail` in the package directory after setup (`just bin-setup`
for Track B). This skips extraction, ELF comparison, and independent audits. Shared Spec changes
need both `just check` and `just bin-check` because the tracks use different Lean versions.

After changing toolchain pins, run `just check` with empty caches. For a Rust nightly change,
also run `just bin-extract` and `just bin-check`. After changing LNSym or its patches,
run `just bin-check` and `just bin-cosim` on an AArch64 host.
