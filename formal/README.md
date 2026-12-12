# Rust-to-Lean tooling

From the repository root on Apple Silicon macOS:

```sh
nix develop --command just lean
```

`just extract` regenerates Lean without building it. The first run needs network
access for the Rust toolchain, the extractors, Lean dependencies, and Mathlib's
prebuilt oleans (`lake exe cache get`); later runs reuse local caches.

## Pins

| What | Where |
| --- | --- |
| nixpkgs | `flake.lock` |
| Hax 0.4.2 (archive hash checked) and the extraction roots | `flake.nix` |
| Rust nightly and components | `rust/rust-toolchain.toml` |
| Charon, Aeneas, Lean, Hax Lean library | `rust/hax.toml` |
| Lean package revisions | `rust/crates/core/proofs/lean/lake-manifest.json` |

Hax 0.4.2 defaults to a different Aeneas build; `rust/hax.toml` overrides it,
and `cargo hax tools show` prints what is active.

## `hax-lean`

The dev shell provides `hax-lean`, which:

- prepares a Miri standard-library sysroot keyed by Rust nightly and platform,
  and passes it to Charon explicitly, so ordinary Miri runs cannot replace it;
- ignores ambient `HAX_*_BINARY` and `RUSTC*` overrides;
- extracts only from the roots listed in `flake.nix`;
- passes `-abort-on-error` to Aeneas to fail fast on translation errors.

## Known upstream model limitations

At the pinned Aeneas revision (`6852e6474ec508930acba4df79977b3483a10d10` in
`rust/hax.toml` / `lake-manifest.json`):

- [`Slice.lean:367`](https://github.com/cryspen/aeneas/blob/6852e6474ec508930acba4df79977b3483a10d10/backends/lean/Aeneas/Std/Slice.lean#L367): unchecked slice access is opaque.
- [`Slice.lean:590`](https://github.com/cryspen/aeneas/blob/6852e6474ec508930acba4df79977b3483a10d10/backends/lean/Aeneas/Std/Slice.lean#L590): indexed unchecked access returns an undefined-operation error.
- [`StringIter.lean:17`](https://github.com/cryspen/aeneas/blob/6852e6474ec508930acba4df79977b3483a10d10/backends/lean/Aeneas/Std/StringIter.lean#L17): character iterator collection is opaque.

Extracted Rust code avoids these operations, so no proof depends on them.

## Static analysis arithmetic

`simplicity_core::analysis` follows the `NodeBounds` recurrences of
`rust-simplicity/src/analysis.rs`, with two deliberate differences at the
integer limits:

- `extra_cells`, `extra_frames`, `max_stack`, `total_cells`, and
  `total_frames` use `checked_add` and return `AnalysisError::Overflow`, where
  upstream adds unchecked `usize`s (`NodeBounds::comp`,
  `NodeBounds::disconnect`).
- Bit widths are `u32` (at most `types::MAX_CELLS`) and `cost` uses
  `saturating_add`, so it is `min(costBound, u32::MAX)` for `costBound` in
  `Spec/StaticAnalysis.lean`; upstream converts `usize` widths with
  `bit_width as u32` in `Cost::of_type`.

Wherever upstream's arithmetic stays in range, the two agree.

## Lean project

`rust/crates/core/proofs/lean/SimplicityCore/` holds:

- `SimplicityCore.Spec` and every module under `Spec/` depend only on
  `Init` and each other. `just verify-hygiene` loads the root in a fresh
  environment and checks this closure and the reachability of every leaf.
  Leaf crypto specs
  (`Digest`, `SHA256`, `Jets/Secp256k1Arith`, `Jets/Secp256k1Curve`)
  depend only on Lean core (`Init`/`BitVec`) so they stay portable across Lean
  versions.
- `Extraction/`: regenerated on every run and committed; CI fails if it drifts.
- `Assumptions/`: seeded once by hax, then handwritten. Models of external
  definitions live here; it is currently header-only.
- `Verification/`: handwritten proofs. hax never touches it.

## Wire programs and execution

The roundtrips in `Spec/Codec.lean`, `Spec/Jets/Bitcoin.lean` and
`Spec/Jets/Elements.lean` preserve arbitrary trailing bits for positive
naturals up to `2^31 - 1`, compact values, all 368 Core jet codes with
either selector, all 428 Bitcoin codes and all 471 Elements codes.
Removing undefined padding cells from `BitMachine.encode` gives exactly the
bit string consumed by `Merkle.valueHash`.

The following results in `Verification/` connect these definitions to Rust.

- `decode_profile_sound` proves topological order, hidden-child restrictions
  and first-visit, left-first DFS postorder for all three profiles.
  `BitcoinCodec.lean` and `ElementsCodec.lean` verify the extension codes.
  `profile_roundtrip` re-encodes the live prefix into any equal-sized buffer and
  recovers every byte, including padding. The Core results are
  `decode_wire_dag_sound`, `encode_wire_dag_sound` and `wire_dag_roundtrip`.
- `word_cmr_refines` proves the word commitment for unaligned spans.
  `hash_compact_value_and_materialize_refines` relates the same decoded
  witness to its compact hash and padded cells in one pass.
- `decode_core_arena_sound` covers expression and redemption modes with an
  empty network commitment table. For a capacity of N records (at most
  8,000,000), use V = 6N + 141 empty variables and V + 1 type slots.
  A successful call establishes `WfTyArena`, injective type denotation,
  `WfNodeArena` and `PayloadsWf`. The Patricia index compares structural
  keys, so uniqueness is independent of hash collisions.
- `decode_and_build_arena_sound` allows arbitrary scratch data. Typing and
  payload validity hold unconditionally on success. The uniqueness clause
  uses valid initial variable kinds and a type capacity or live count at
  most `2^31` because the high pointer bit marks leaves. This is soundness
  of the inferred concrete types. It does not establish a most-general
  substitution theorem.
- `decode_core_exec_sound` connects successful Core assembly to
  `Simplicity.eval` for any live root, with the encoded input, successful
  bounds checks, enough memory and fuel, and unsaturated cost. The live
  prefix is nonempty. Hidden wires map to the sentinel and each live wire
  maps to the number of preceding live records. `TypedRoot` ties the last
  wire to its typed operation, CMR and compact witness assignment.
  `InferIdentity.lean` proves the concrete chain for `0x20` with no
  premises. It decodes the identity, infers Unit at both ends, computes
  cost 100 and executes with six steps of fuel.
- `assemble_bitcoin_program_into_sound` in `BitcoinAssembly.lean` and
  `assemble_elements_program_into_sound` in `ElementsAssembly.lean` prove
  canonical wire order and byte-for-byte replay on success in either mode.
  Assembly checks both endpoints of every jet against the selected catalog
  before appending its CMR. Success alone establishes the typed arena and
  compact witness assignment, with no separate endpoint premise.
  Execution agrees with `Simplicity.eval` for a well-formed run under the
  same input and resource conditions as Core.

## Consensus admission and pruning

- For N digests within the DAG limit and two N-slot order buffers,
  `check_maximal_sharing_into_iff` proves that the 32-pass radix check
  succeeds if and only if the digests are pairwise distinct. Given valid
  references and N digest slots, `verify_wire_sharing_into_iff` proves the
  same for `check_wire_sharing` on live IHRs and domain-separated hidden
  CMRs. Both checks return `SharingNotMaximal` exactly when a digest repeats.
  Neither assumes collision resistance.
- `consensus_bounds_profile_into_refines` checks the live root count and
  every jet ID and CMR before using the selected profile's cost table.
- `consensus_bounds_into_refines` covers every row of a well-typed live
  slice without fail nodes, with a valid word width, length and workspace.
  It tracks both tail-call states for cells, UWORDs and frames.
  `check_consensus_admission_refines` checks memory, budget and minimum
  cost in order. `consensus_fuel` transfers the accepted cost to the
  ordinary execution theorem.
- `exec_into_tracked_erases` preserves the result and all machine buffers
  given room for the visit mask. Starting from zero, `check_coverage_on_trace`
  requires a dispatch at every live node and both branches of every case.
- In the pure specification, pruning preserves the CMR and evaluation on
  the recorded trace. `hide_refines` checks the extracted edge decision.
  `prune_wire_dag_into_sound` checks the emitted root CMR against the
  original live root. `project_witness_value_into_refines` relates compact
  reads and writes for structurally narrowed, well-formed types on 64-bit
  targets with fewer than 2^30 old type slots and valid starting cursors.
- `prune_core_program_into_sound` covers the full program API. On success
  the decoded output has the original root CMR, replays successfully and
  passes coverage. `Strict.checked` establishes canonical wire order and
  maximal sharing for that output. These replay checks take place after
  wire traversal, type inference, witness projection and encoding.

## Verification tracks and TCB boundaries

`SimplicityCore/Spec/` serves as the shared mathematical contract for two
complementary verification tracks:

- **Track A (active — source-level refinement via Hax/Charon/Aeneas):** proves
  in `SimplicityCore/Verification/` that the extracted Rust crate refines
  `Spec/`. This covers SHA-256 (including `hash_bytes` and `bip340_tag`),
  Merkle roots, arenas, static analysis, all 16 Bit Machine combinators and
  **368 / 368 Core, 428 / 428 Bitcoin and 471 / 471 Elements jets (100%)**.
  `BitcoinCatalog.lean` and `ElementsCatalog.lean` check structural arrows,
  widths, costs and CMRs for every row, including inherited Core IDs.
  Panic freedom also covers malformed contexts and type arenas.

  `Spec/Jets/Tx.lean` and `Spec/Jets/Bitcoin.lean` define the transaction
  and Taproot operations and the typed Bitcoin catalog. `JetsTx.lean` and
  `JetsTxCells.lean` verify the shared kernels and cell encodings.
  `BitcoinCache.lean` verifies cache and run preparation. For a well-formed
  run, `BitcoinExecution.lean` verifies IDs 368 through 427 and
  `BitcoinMachine.lean` combines them with Core in
  `exec_into_bitcoin_refines_eval`.

  `Spec/Jets/ElementsTx.lean` and `Spec/Jets/Elements.lean` specify
  the Elements transaction, Taproot operations and typed catalog.
  `ElementsCache.lean` relates the extracted `jets::elements` cache and run
  to prepared input and output views, including issuance, proof hashes,
  null-data scripts and sorted fee totals modulo `2^64`.
  `ElementsExecution.lean` verifies IDs 368 through 470. For a well-formed
  run, `ElementsMachine.lean` combines them with Core in
  `exec_into_elements_refines_eval`.

  For IDs 342 through 367, `JetsSecp256k1Curve.lean` connects the extracted
  kernels to the pure specification, including the observable Jacobian
  scale, sum tags and unused padding. `Secp256k1CurveMath.lean` proves the
  coordinate laws, decompression parity and SWU curve membership for every
  input. When two mapped points cancel, the consensus hash-to-curve
  operation returns the cleared pair `(0, 0)`.

  `Secp256k1Group.lean` identifies the affine law with Mathlib’s elliptic
  curve group and proves the generator order and endomorphism action.
  The signed-window, scalar-split and shared-denominator proofs feed
  `ecmult_correct` in `Secp256k1Ecmult.lean`. Both signature jets imply
  `s • G + (n - e) • P = R`, where `e` is the tagged challenge reduced
  modulo `n`. Acceptance implies `pk, r < p`, `s < n`, and even y-coordinates
  for both `P` and `R`.
  `check_sig_verify` first hashes the 64-byte message under the
  `Simplicity\x1fSignature` tag.

  For the 18 secp256k1 arithmetic jets (IDs 324 through 341),
  `Verification/JetsSecp256k1Arith.lean` interprets
  little-endian limbs as natural numbers and proves the carry, borrow,
  multiplication, reduction and 256-step exponentiation loops correct.
  Kernel-checked Pratt certificates establish primality of both `p` and `n`.
  Fermat’s theorem in `ZMod` gives inversion for nonzero residues, with
  zero mapped to zero. The square-root jet returns the canonical
  `x^((p+1)/4) mod p` exactly for squares. A nonsquare writes a zero tag
  and skips 256 padding bits. Both endomorphism constants are proved to
  be nontrivial cube roots of unity in their respective fields.
  For streaming SHA-256 and `tapdata_init` (IDs 310 through 323), one
  parameterized addition proof covers all ten fixed widths from 1 to 512
  bytes. The same byte loop handles present chunks in both buffer formats.
  Absent payloads occupy their full frame width and their bits are ignored.
  Finalization reuses the SHA-256 padding and compression proofs.
  The scalar proofs share a big-endian codec across widths and prove
  the exact two-limb product and quotient/remainder. The window proofs
  use a 96-bit snapshot. The shift and rotation proofs include overshifts
  and rotations by multiples of the word width. `eq_256` reads both
  operands before writing its result. `exec_core_jet_refines` permits overlapping
  and unaligned ranges and preserves every bit outside the output.
  Every failed evaluation returns `JetError::Failed` with all cells unchanged.
  This covers a false `verify`, a block count of at least 2^55, an addition
  reaching 2^61 bytes, and all seven fallible curve and signature jets
  (`scale`, `linear_combination_1`, `hash_to_curve`, `linear_verify_1`,
  `point_verify_1`, `bip_0340_verify` and `check_sig_verify`).
  Given a well-formed arena, `node_push_core_jet` checks the structural
  arrow, including shared word halves, and binds the jet ID and CMR.
  The generic `node_push_jet` requires the caller to supply that correspondence.
  Charon, Aeneas, `CoreModels`, `rustc`, and LLVM remain in the trusted
  computing base (TCB). Every
  constant in `SimplicityCore` is kernel-audited against `[propext,
  Classical.choice, Quot.sound]`; compiler-trust tactics (`native_decide`,
  `bv_decide`, `decide +native`) are forbidden.
- **Track B (planned — binary-level refinement for leaf crypto kernels):** a
  separate future Lake package (e.g. `proofs/lean-bin/`, tracking its own Lean
  4 toolchain for `lean-sail` or `LNSym`) can import the `Init`-only leaf specs
  from `Spec/` directly and prove that `rustc --release` machine code for
  self-contained leaf kernels (such as `sha256::compress`, which compiles with
  zero heap allocation and zero panic paths) refines `Spec/`. That removes
  Charon, Aeneas, `CoreModels`, `rustc`, and LLVM from the leaf-kernel TCB,
  while keeping any binary-proof tactics (`bv_decide` / `Lean.ofReduceBool`)
  strictly isolated inside `proofs/lean-bin/`.

After changing only handwritten Lean, `lake build --wfail` in the Lean project is
enough. A successful build checks the proofs against the extracted model; it is
not a proof that the model matches the compiled Rust.

## Upgrades

Upgrade Hax, its extractor pins, the Rust toolchain, and the Lean pins together,
then run `just check` with empty caches before accepting the change. Other
platforms are not configured.
