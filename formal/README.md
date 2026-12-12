# Formal verification guide

Track A checks the Rust source of `simplicity-core`. Track B checks selected functions in a
linked AArch64 binary. Both prove agreement with the same Lean specification, which also
builds on its own.

## Five-minute auditor walkthrough

1. **Read the claim (1 minute).** Open the [theorem index](../docs/paper/README.md#theorem-index)
   or build the PDF with `just paper`. Theorem C.2 bounds cell usage throughout execution
   with tail composition optimization.
2. **Check the hypotheses (2 minutes).** In [`tco_cellBound_correct`](../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailBounds.lean#L95),
   find the core restriction `t.IsCore`, the initial two frames and the arbitrary visited state
   `u`. Compare [`tcoTotalCells`](../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailBounds.lean#L18)
   with Figure 5. It adds the input and output widths to the larger temporary bound.
3. **Trace the boundary (2 minutes).** [`tcoTotalCells_admission`](../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailBounds.lean#L114)
   relates admission accounting to the clipped bound. This arithmetic result leaves the
   [high-level spend evaluator](../rust/crates/simplicity/src/bit_machine/trace.rs) outside both tracks.
   Compare the [trust assumptions](#2-trusted-computing-base) before applying a result to an implementation.

For independent kernel replay, run `just spec-check` after [local setup](#6-reproducing-and-auditing-locally).
Allow extra time for first-time downloads and compilation.

## 1. Packages and source layout

Paths beginning with `proofs/` are relative to [`rust/crates/core`](../rust/crates/core).

| Lake package | Directory | Lean | Dependencies | Check |
| --- | --- | --- | --- | --- |
| `simplicity-spec` | [`proofs/spec`](../rust/crates/core/proofs/spec) | 4.31.0 | Only `Init` | `just spec-check` |
| `simplicity-core` (Track A) | [`proofs/lean`](../rust/crates/core/proofs/lean) | 4.31.0 | Hax, Aeneas, Mathlib | `just check` |
| `simplicity-bin` (Track B) | [`proofs/lean-bin`](../rust/crates/core/proofs/lean-bin) | 4.35.0 | Patched LNSym | `just bin-check` |

The standalone and Track B packages set `srcDir = "../lean"` for the shared specification.
All three checks treat warnings as errors. The following directories live under
[`proofs/lean/SimplicityCore/`](../rust/crates/core/proofs/lean/SimplicityCore).

| Directory | Role |
| --- | --- |
| [`Spec/`](../rust/crates/core/proofs/lean/SimplicityCore/Spec) | Mathematical definitions and proofs using only Lean's `Init` |
| [`Extraction/`](../rust/crates/core/proofs/lean/SimplicityCore/Extraction) | Committed `hax-lean` output. CI fails if regeneration changes it. |
| [`Assumptions/`](../rust/crates/core/proofs/lean/SimplicityCore/Assumptions) | Hax seeds the external model file once. It currently defines no models. |
| [`Verification/`](../rust/crates/core/proofs/lean/SimplicityCore/Verification) | Handwritten proofs relating the extracted code to the specification |

### Toolchain pins

| Component | Source of truth |
| --- | --- |
| Nixpkgs | [`flake.lock`](../flake.lock) |
| Hax 0.4.2 (hash-checked) & extraction roots | [`flake.nix`](../flake.nix) |
| Rust nightly & components | [`rust/rust-toolchain.toml`](../rust/rust-toolchain.toml) |
| Charon, Aeneas, Track A Lean, `hax-lean-lib` | [`rust/hax.toml`](../rust/hax.toml) |
| Lean package locks | [`proofs/spec/lake-manifest.json`](../rust/crates/core/proofs/spec/lake-manifest.json), [`proofs/lean/lake-manifest.json`](../rust/crates/core/proofs/lean/lake-manifest.json), [`proofs/lean-bin/lake-manifest.json`](../rust/crates/core/proofs/lean-bin/lake-manifest.json) |
| Track B target, codegen flags, linker script | [`justfile`](../justfile) (`bin-build`), [`rust/crates/bin-abi/link.ld`](../rust/crates/bin-abi/link.ld) |

The `hax-lean` wrapper keys its Miri sysroot by nightly and platform, clears compiler and
extractor overrides, selects the roots in `flake.nix`, and passes `-abort-on-error` to Aeneas.
Run `cargo hax tools show` from `rust/` to inspect the active versions.

## 2. Trusted computing base

All three packages rely on the specification expressing the intended semantics and on the
Lean kernel. External `leanchecker` replays the compiled declarations. The table lists the
additional assumptions needed to apply each result.

| Scope | What must be trusted |
| --- | --- |
| Standalone Spec | No Rust toolchain, extractor, or external Lean library is needed. This package makes no claim about an implementation. |
| Track A | Hax, Charon, Aeneas, and `CoreModels` must faithfully represent Rust. Applying the source result to a binary also requires trusting `rustc`, LLVM, and the linker. |
| Track B | LNSym's AArch64 model and [four patches](../rust/crates/core/proofs/lean-bin/patches), the [ELF reader](../rust/crates/core/proofs/lean-bin/Tools/extract_elf.py), and a loader and caller that satisfy the [entry conditions](#4-what-track-b-proves). The proofs start from instruction bytes, independently of the compiler and extractors. |

**Boundary.** The [high-level crate](../rust/crates/simplicity) and its
[tail-call spend evaluator](../rust/crates/simplicity/src/bit_machine/trace.rs) are outside
both tracks. Track B covers only the [listed symbols](#4-what-track-b-proves).
Full analysis traversal and `bit_machine::exec_into` have source proofs only.

**Audits.** Both tracks reject local axioms and opaque declarations and allow only
`propext`, `Classical.choice`, and `Quot.sound` as reachable axioms. This excludes
`sorryAx` and extra axioms introduced by native decision procedures. Source lints also
check for forbidden constructs such as `debug.skipKernelTC`. Track A additionally rejects
unsafe or partial declarations and checks in a fresh environment that `SimplicityCore.Spec`
imports every Spec module and nothing outside Spec and `Init`.

**Aeneas limitations.** The [pinned revision](../rust/crates/core/proofs/lean/lake-manifest.json)
models [unchecked slice access](https://github.com/cryspen/aeneas/blob/6852e6474ec508930acba4df79977b3483a10d10/backends/lean/Aeneas/Std/Slice.lean#L367)
and [character iterator collection](https://github.com/cryspen/aeneas/blob/6852e6474ec508930acba4df79977b3483a10d10/backends/lean/Aeneas/Std/StringIter.lean#L17)
as opaque and returns an undefined-operation error for
[unchecked indexing](https://github.com/cryspen/aeneas/blob/6852e6474ec508930acba4df79977b3483a10d10/backends/lean/Aeneas/Std/Slice.lean#L590).
The extracted core avoids these operations.

## 3. What Track A proves

### Shared specification

These results live under [`Spec/`](../rust/crates/core/proofs/lean/SimplicityCore/Spec) and
also build in the standalone package.

| Module | Result |
| --- | --- |
| `Term.lean` | Constructive completeness for the nine core combinators (`simplicity_completeness`) |
| `Semantics.lean` | Assertion pruning (`eval_assertl_sound`, `eval_assertr_sound`), delegation elimination (`eval_elimDisconnect`), and commitment preservation when swapping branches (`cmr_disconnect_swap`) |
| `MerkleRoot.lean` | TMR, CMR, IMR, IHR, and AMR, including `imr_eq_cmr_of_isCore`. Witness values and the right child of `disconnect` do not affect CMR. |
| `Translate.lean` | Bit Machine translation for all 16 combinators (`translate_correct`, `translate_never_crashes`) |
| `StaticAnalysis.lean` | `cellBound_correct`, `frameBound_correct`, `costBound_correct`, `program_cellBound_correct`, and `program_frameBound_correct` |
| `Codec.lean` | Natural and compact value roundtrips and prefix-free Core jet codes |
| `Admission.lean` | Tail-call bounds, sharing, and coverage conditions |
| `Prune.lean` | `prune_preserves_cmr` and `prune_preserves_eval_on_trace` |
| [`Paper/`](../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper) | Pure-`Init` formalization of O'Connor's paper (`Paper/Examples.lean`, `Paper/Adders.lean`, `Paper/TailComposition.lean`, `Paper/TailBounds.lean`): finite-type bijections (`tyCardEquiv`), `notTerm_correct`, degenerate assertions, `basicVerify_eval`, Theorems 2.2 (`halfAdder_correct`), B.1 (`fullAdder_correct`, `fullAdder_eq_sum`), C.1 (`tco_translate_correct`), C.2 (`tco_cellBound_correct`), and agreement with `Spec/Admission.lean` (`tcoExtra_space`, `tcoExtra_admission`, `tcoTotalCells_admission`) |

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
- **Execution.** The extracted Bit Machine (`bit_machine::exec_into`) executes **without
  tail-call optimization**. Track A admission proofs verify the consensus tail-call accounting
  (`Spec/Admission.lean`), while `Spec/Paper/TailComposition.lean` and `Spec/Paper/TailBounds.lean`
  prove Theorems C.1–C.2 for the core tail-call translation and match `fold`/`totals`.
  `exec_into_tracked_erases` shows that
  recording visits preserves execution. With a zeroed mask, `check_coverage_on_trace` requires
  every node and both branches of every case to be visited.
- **Pruning.** `hide_refines`, `prune_wire_dag_into_sound`, and
  `project_witness_value_into_refines` cover generic operations. For **Core, Bitcoin, and
  Elements** programs, `prune_core_program_into_sound`, `prune_bitcoin_program_into_sound`,
  `prune_elements_program_into_sound`, and `StrictFor.checked` establish an unchanged root CMR,
  canonical maximal sharing, and full coverage on replay.

## 4. What Track B proves

The historically named
[linked program](../rust/crates/core/proofs/lean-bin/SimplicityBin/Program/Sha256.lean)
holds the complete linked ELF image: **59 exports and 6 internal functions**. The proofs use individual programs for
26 exports and `text_program` for the other 33 and the internal functions. Together they cover
all 2,909 instructions in `[0x10000, 0x12d74)`. The 672 bytes of `.rodata` at `0x20000`
hold SHA-256 round constants, six Merkle IVs, and secp256k1 constants.

The table groups the [proof modules](../rust/crates/core/proofs/lean-bin/SimplicityBin) by
exported and internal symbol counts.

| Proof Module (`SimplicityBin/`) | Symbols (Export + Internal) | What Is Proved |
| --- | ---: | --- |
| `Sha256Prims`, `Sha256Round`, `Sha256Compress`, `Sha256CompressLemmas`, `CompressInto` | 8 + 2 | `ch`, `maj`, `bsig0/1`, `ssig0/1`, `round`, 16-word ring `compress` (3,586 steps), `compress_2x32_into`, `compress_half_into` |
| `Merkle` | 8 + 0 | `compress_2x32/half`, `tmr_sum/prod`, `cmr_comp/injl`, `ihr_finalize`, `amr_comp` (`bl` composition + `.rodata` IV checks) |
| `Types` | 3 + 2 | `ty_bit_width`, `ty_pad_left`, `ty_pad_right` on `#[repr(C)]` `TyEntry` slices (success, bad index, invalid tag, invalid child, or non-sum) |
| `CoreJets` | 11 + 0 | `verify`, `add_32`, `full_add_32`, `eq_32`, `and/or/xor/ch/maj_32`, `sha_256_iv`, `sha_256_block` vs. `CoreJet.eval` |
| `BitMachinePrims` | 5 + 1 | `get_bit`, `set_bit`, `is_consensus_cost_valid`, `total_frames`, `total_cells` (+ internal `analysis::total_cells`) |
| `Secp256k1Arith`, `Secp256k1Mul`, `Secp256k1ScalarRows`, `Secp256k1ScalarKernel`, `Secp256k1ScalarMul` | 15 + 1 | Field `normalize/negate/add/is_zero/is_odd/multiply/square/multiply_beta` + scalar `normalize/negate/add/is_zero/multiply/square/multiply_lambda` (+ internal `scalar_multiply`) on all 256-bit inputs |
| `Secp256k1Calls`, `Secp256k1Curve`, `Secp256k1Add`, `Secp256k1Rescale` | 9 + 0 | `gej_is_infinity`, `gej_negate`, `ge_is_on_curve`, `gej_double`, `gej_add`, `gej_add_ge`, `gej_equiv`, `gej_ge_equiv`, `gej_rescale` (all branches, sharing caller-frame lemmas in `Secp256k1Calls`) |

The [entry conditions](../rust/crates/core/proofs/lean-bin/SimplicityBin/Abi.lean) require the
program at its linked address, an aligned stack, and no pending model error. Memory proofs
also specify the required buffer sizes and separation from the stack and immutable image.
The six internal functions are the two SHA-256 compression helpers, both type padding
helpers, `analysis::total_cells`, and `secp256k1_arith::scalar_multiply`.

For the exported functions, the proofs establish return to `x30` without a model error, the
specified result, register preservation, and bounds on memory writes. The `*_pre_satisfiable`
witnesses show that the entry conditions can be met. `Secp256k1Add.lean` also checks
`all_branches`. `ByteMem.lean` supplies kernel-checked memory lemmas in place of LNSym lemmas
that depend on `bv_decide` axioms.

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

Run `nix develop` at the repository root on Apple Silicon macOS. The first run downloads
toolchains, dependencies, and Mathlib's compiled modules.

| Command | What it checks |
| --- | --- |
| `just check` | Run `rust-check`, `lean`, `spec-check`, and `verify-hygiene` in order |
| `just rust-check` | Check formatting, build the workspace, run tests and doctests, and deny Clippy and rustdoc warnings |
| `just extract` | Regenerate the committed Rust extraction with `hax-lean` |
| `just lean` | Run extraction, fetch Mathlib's cache, and build Track A with `--wfail` |
| `just spec-check` | Build the standalone Spec with `--wfail` and replay `SimplicityCore.Spec` with `leanchecker` |
| `just verify-hygiene` | Scan Aeneas logs, check axioms, orphan modules and Spec isolation, replay the kernel, and lint sources |
| `just bin-check` | Run `bin-sync` and `bin-setup`, build and replay proofs, audit instructions, axioms and imports, lint sources, and require a clean tree |
| `just bin-extract` | Relink the ELF and regenerate `SimplicityBin/Program/Sha256.lean` |
| `just bin-cosim` | Run 200 random tests per instruction class by default and the directed cases in `Tools/Cosim.lean` on AArch64 |

For a quick proof edit, run `lake build --wfail` in the relevant package after setup.
For Track B, run `just bin-setup` first. A local Lake build skips extraction, ELF comparison,
and the independent audits. Run the relevant gate before submitting changes. Shared Spec
edits need both gates because the tracks use different Lean versions.

After changing toolchain pins, run `just check` with empty caches. For a Rust nightly change,
also run `just bin-extract` and `just bin-check`. After changing LNSym or its patches,
run `just bin-check` and `just bin-cosim` on an AArch64 host.
