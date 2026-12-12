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
| Track B: Lean, LNSym revision, LNSym patches | `rust/crates/core/proofs/lean-bin/{lean-toolchain,lake-manifest.json,patches/}` |
| Track B: bare-metal target, codegen flags, link layout | `justfile` (`bin-build`), `rust/crates/bin-abi/link.ld` |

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
  versions. Track B compiles all of `Spec/` on its own Lean toolchain too, so
  every module must build with `--wfail` on both.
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
  `bv_decide`, `decide +native`) and `debug.skipKernelTC` are forbidden.
- **Track B (active — binary-level refinement via
  [LNSym](https://github.com/leanprover/LNSym)):** proves that the AArch64
  machine code of a linked ELF refines `Spec/`, which removes Charon, Aeneas,
  `CoreModels`, `rustc`, and LLVM from the TCB of every proved symbol. It
  covers `sha256`, the `merkle` root constructors, `types` width and padding
  arithmetic, eleven core jet exports, the cell accessors, the analysis
  totals, eleven secp256k1 field and scalar primitives and eight curve exports.
  The full analysis traversal and `bit_machine::exec_into` remain outside
  the binary proofs.
  - `rust/crates/bin-abi/`: a `no_std` crate of logic-free `extern "C"`
    forwarders (`r4s_*`) over `simplicity-core`. Its `Linked` instance of
    `sha256::Compress` makes `simplicity-core`'s in-place hash helpers reach
    the proved `r4s_sha256_compress` by `bl`. Its `secp256k1::Field` and
    `secp256k1::Curve` implementations route the shared curve formulas
    through the proved field and point exports.
    The ABI crate is outside the extraction roots.
  - `just bin-build`: builds it as a `staticlib` for
    `aarch64-unknown-none-softfloat` with the pinned nightly and
    `-C opt-level=2 -Cjump-tables=no -C panic=abort -C codegen-units=1
    -C llvm-args=-aarch64-br-merging-base-cost=-1 -C llvm-args=-max-store-memset=24
    -Z merge-functions=disabled -Z fixed-x18 -D warnings`,
    then links it with the toolchain's `rust-lld` and `link.ld` (`.text` at
    `0x10000` with the `r4s_sha256_*` functions first, `.rodata` on its own
    page at `0x20000` with the `K` table first, each in its own `PT_LOAD`)
    into an `ET_EXEC` with no relocations and no undefined symbols
    (`rust/target/bin-abi/simplicity-bin-abi.elf`). `-Z fixed-x18` keeps LLVM
    off the platform register `x18`, which some hosts (macOS among them)
    clobber asynchronously, e.g. on preemption. `rustc` warns that
    `-C target-feature=+reserve-x18` is deprecated in favour of
    `-Z fixed-x18`. The prebuilt
    `core` is not built with `-Z fixed-x18`, so the build passes
    `-C unsafe-allow-abi-mismatch=fixed-x18`. No `core` code reaches `.text`:
    the `r4s_*` functions and an allowlist of `simplicity_core` functions they
    call must tile it. The negative branch-merging cost stops LLVM from fusing
    the bounds checks of `types` into `ccmp` chains, which LNSym does not
    model. Disabling function merging keeps `r4s_jet_ch_32` and
    `r4s_sha256_ch` at distinct addresses even when the bodies match.
  - `rust/crates/core/proofs/lean-bin/`: a separate Lake package on its own
    Lean toolchain (`v4.35.0`). It compiles `SimplicityCore.Spec` verbatim from
    `../lean` (no copy) and requires LNSym at a pinned revision plus
    `patches/`:
    - `0001`: `EXTR`/`ROR (immediate)`, which upstream does not model;
    - `0002`: a linter setting so `lake build --wfail` can pass;
    - `0003`: more scalar ARMv8.0-A forms that rustc emits and upstream does
      not model: `LDR`/`STR` (register offset, and immediate pre-indexed;
      GPR and SIMD&FP), `LDRB`/`STRB` (register offset, pre-indexed),
      `LDUR`/`STUR`/`LDURB`/`STURB` (GPR), `CSINC`/`CSINV`/`CSNEG` (so
      `CSET`, `CSETM`, `CINC`, `CINV`, `CNEG`), `ADD`/`ADDS`/`SUB`/`SUBS`
      (extended register) and `TBZ`/`TBNZ`. It also fixes upstream `FMOV`,
      `DUP` and `INS` (general), which use `SP` for register 31 where the
      architecture uses `XZR`/`WZR`: a change to the trusted model itself,
      confirmed on hardware.
    - `0004` models `UMADDL` including its `UMULL` alias. It zero-extends
      both 32-bit factors and adds their product to the 64-bit accumulator
      modulo 2⁶⁴. Directed cases cover high input bits, overflow, register
      overlap and register 31 in each operand position.

    Every patched form has random-instruction generators for LNSym's
    co-simulation against the host CPU, whose harness `0003` extends to set
    and compare `SP`, a data window of memory and the next `PC`.
  - `Tools/extract_elf.py`: reads the instruction words from the raw bytes of
    the ELF's `.text`, at their linked addresses, into
    `SimplicityBin/Program/Sha256.lean`, checking that the proved `r4s_*`
    functions and the allowlisted `simplicity_core` functions
    (`compress_2x32_into::<Linked>`, `compress_half_into::<Linked>`,
    `types::ty_pad_left`, `types::ty_pad_right`, `analysis::total_cells`,
    matched by mangled name)
    tile `.text` exactly. Every other symbol is allowlisted by type too:
    `STT_FILE`, the local `$x`/`$d` mapping symbols (`$x` only in `.text`),
    the six Merkle IVs and four curve constants (`STT_OBJECT`, 32 bytes each,
    word-aligned in `.rodata`). Any other symbol, including an `STT_NOTYPE` or
    `STT_GNU_IFUNC` function, fails the extraction. It emits each function's
    entry and each static object's address as a named constant (`entry_r4s_*`,
    `entry_compress_2x32_into`, …, `iv_tmr_sum`, …), which the theorems use
    instead of literal addresses. Standalone leaves get one `Program` each.
    Callers and their callees use `text_program`, all of `.text` (2,611 instructions),
    so a `bl` lands in the same program. It copies the raw bytes of
    `.rodata` (the SHA-256 round constants `K`, six Merkle IVs, the field
    representatives of 0, 1 and 3/2, and the curve coefficient 7) as `rodata` at
    `rodata_base`. Preconditions use the generated section extents
    `text_base`, `text_size` and `rodata_size`. Section
    types are an allowlist: only `SHT_NULL` (section 0), `SHT_PROGBITS`,
    `SHT_SYMTAB` and `SHT_STRTAB`, so no relocation, dynamic or `SHT_NOBITS`
    section can appear. It checks the loader view too. `.text` and `.rodata`
    must be the only allocated sections, both `SHT_PROGBITS` and never
    `SHF_WRITE`: `.text` with flags exactly `SHF_ALLOC | SHF_EXECINSTR`,
    `.rodata` with exactly `SHF_ALLOC`, on a later page. Exactly two
    `PT_LOAD`s must map them byte for byte (`p_vaddr = p_paddr = sh_addr`,
    `p_offset = sh_offset`, `p_filesz = p_memsz = sh_size`), flagged exactly
    `PF_R | PF_X` and exactly `PF_R`. Besides them, only an empty,
    non-executable `PT_GNU_STACK` is allowed. Every header, section and
    segment is bounds-checked against the file. `llvm-objdump` annotates
    comments and backs two defence-in-depth lints: no word may name
    `x18`/`w18`, and none may be a floating-point instruction or name a
    SIMD&FP or SVE register (`b0`–`b31`, `h`, `s`, `d`, `q`, `v`, `z`, `p`).
    `just bin-sync` fails if the committed file differs from a
    fresh link.
  - `SimplicityBin/`: for `sha256::{ch, maj, bsig0, bsig1, ssig0, ssig1,
    round}`, from an AAPCS64 entry state (`SimplicityBin.Abi.Entry`, plus
    32-byte, non-wrapping buffers for `round`), running the linked code
    returns to `x30` with no model error, yields the `Spec` result (in `x0`,
    or in `*out` for `round`), preserves `sp`, the platform register `x18`,
    `x19`–`x30`, and all SIMD registers, and changes no memory outside
    `*out`. Each precondition has a `*_pre_satisfiable` witness, so no
    theorem holds vacuously. `round`'s witness is concrete: non-null `state`
    (`0x30000`) and `out` (`0x40000`) buffers, disjoint from each other, from
    `.text` and from `.rodata`, with `sp = 0x50000` and `x30 = 0x100000`.
  - `SimplicityBin/Sha256Compress.lean`: the same for the whole compression
    function. `r4s_sha256_compress(state: &mut [u32; 8], block: &[u8; 64])`
    forwards to `sha256::compress_into`, which keeps the message schedule in
    a 16-word ring on the stack (`Wₜ₊₁₆` overwrites `Wₜ`, as `Spec`'s
    `compressLoop` slides its window) and which `rustc` inlines into 115
    instructions (3586 executed) with no calls and no libcalls. From an entry
    state whose `.rodata` holds the extracted bytes and whose `*state` (32
    bytes at `x0`), `*block` (64 bytes at `x1`), 160-byte stack frame below
    `sp`, `.text` and `.rodata` are pairwise disjoint and non-wrapping
    (`CompressPre`), `compress_machine_code_correct` shows that the code
    returns to `x30` with no model error and `*state` (little-endian words)
    replaced by `Spec`'s `SHA256.compress (*state) (*block)` (the block read
    as sixteen big-endian words), changing only `x1`–`x17`, `NZCV` and
    memory in `*state` and the frame. Each segment is simulated once
    symbolically; the two loops are closed by induction over their
    invariants, and `Sha256Ring.lean` proves the ring rounds equal
    `compressLoop`. `compress_pre_satisfiable` holds for every input: for
    any `*state` value `H` and any 64-byte `*block`, it builds a `CompressPre`
    state holding them at `state = 0x30000` and `block = 0x40000`, with
    `sp = 0x50000`, `x30 = 0x100000` and `.rodata` loaded at `rodata_base`.
    Every lemma, `bitvector` ones included, is kernel-checked without
    `bv_decide`. `compress_machine_code_correct` is stated over
    `text_program`, so callers compose it at their `bl`.
  - `SimplicityBin/ByteMem.lean`: byte-level read-over-write rules for the
    copies below, and kernel-checked restatements of LNSym's
    `read_mem_bytes_of_write_mem_bytes_same` and
    `Memory.read_bytes_write_bytes_same` (`state_simp_rules`), whose LNSym
    proofs go through a `bv_decide` lemma. `CompressInto.lean`,
    `Merkle.lean`, `Types.lean`, `CoreJets.lean`, `BitMachinePrims.lean` and
    `Secp256k1Arith.lean` use the kernel-checked rules.
  - `SimplicityBin/CompressInto.lean`: `sha256::compress_2x32_into::<Linked>`
    and `compress_half_into::<Linked>` copy the 32-byte halves into a block on
    their stack (272-byte frame), `bl r4s_sha256_compress` and serialize the
    state big-endian into `*out`. Each is proved as a prologue (142 or 80
    instructions), `compress_machine_code_correct` at the `bl`, and an
    epilogue (71): 3799 and 3737 instructions. `HashPre`/`HashPost` carry the
    frame: `*out`, the stack frame, `.text` and `.rodata` pairwise disjoint,
    inputs disjoint from what is written; on exit only `x0`–`x17`, `NZCV`
    and `pc` changed among the registers, and memory only in `*out` and the
    frame.
  - `SimplicityBin/Merkle.lean`: `r4s_compress_2x32`/`r4s_compress_half`
    (tail calls, 3800/3738 instructions) refine `SHA256.compress2x32`/
    `compressHalf`. `r4s_tmr_sum`, `r4s_tmr_prod`, `r4s_cmr_comp` (3805) and
    `r4s_cmr_injl` (3742) load their `static` IV with `adr`, whose 32 bytes
    `decide +kernel` compares with `Spec`'s literal, and tail-call the same;
    `r4s_ihr_finalize` (7572 instructions, two `bl`s) and `r4s_amr_comp`
    (11396, three) keep intermediate hashes on their stack. Each composes its
    own symbolically simulated segments with the theorems above, and
    corollaries restate the results as `Merkle.typeRoot`, `Merkle.cmr`,
    `Merkle.ihr` and `Merkle.amr` of `Spec` types and terms. Every
    precondition has a witness for all input hashes.
  - `SimplicityBin/Types.lean`: `r4s_ty_bit_width`, `r4s_ty_pad_left` and
    `r4s_ty_pad_right` run `types::{ty_bit_width, ty_pad_left, ty_pad_right}`
    on the real `#[repr(C)]` 16-byte `TyEntry` slice. `TyAt tys len s i A`
    reads entry `i` of the arena in memory as the `Spec` type `A` (tag, child
    entries, `bit_width = A.bitSize`). For an in-range index the exports
    return `0` and store `A.bitSize` (15 instructions), `Ty.padL A B` or
    `Ty.padR A B` (37, including the `bl` into `ty_pad_*` and unpacking its
    `Result`); for an out-of-range one (`tys_len < len` or `len ≤ idx`) they
    return `TyError::OutOfBounds` and leave `*out` alone (5 or 8; 13 or 16).
    An in-range but malformed entry returns the `TyError` of the Rust code
    with `*out` unchanged: `InvalidTag` for a tag above `TY_PROD` (13; 21),
    `NotSum` for a unit or product given to `ty_pad_*` (23) and
    `InvalidChild` for a sum whose left (26) or right (29) child index is not
    below `len`. Every theorem states the full register frame (callee-saved `x19`, `x30`
    and `sp` restored) and memory frame. `simp` steps each path with the
    generated step theorems and decides every branch from the hypotheses
    through flag lemmas proved from `AddWithCarry`. The witnesses are
    parametric: any type whose arena fits (`arena A 0` encodes `A` in
    memory), any `tys_len`, `len`, `idx` for the out-of-range paths, and any
    invalid tag, non-sum tag or out-of-range child for the malformed ones.
  - `SimplicityBin/CoreJets.lean` proves all eleven core jet exports against
    `CoreJet.eval` in the shared `Spec/Jets/Core.lean`. Words arrive in
    `w0`–`w2`. A bit argument is true when its word is nonzero. Every proof
    gives the return PC, the register and memory frame and the absence of
    model errors. The instruction counts include the return.

    | Export suffix after `r4s_jet_` | Steps | Result |
    | --- | ---: | --- |
    | `verify` | 3 | `0` on failure, `1` on success |
    | `add_32` | 4 | Carry in bits 0–31 of `x0`, sum in bits 32–63 |
    | `full_add_32` | 8 | Same packing, with carry-in from `w0` |
    | `eq_32` | 3 | `0` or `1` |
    | `and_32`, `or_32`, `xor_32` | 2 each | Bitwise result in `w0` |
    | `ch_32`, `maj_32` | 4, 5 | `SHA256.ch`, `SHA256.maj` |
    | `sha_256_iv` | 21 | Eight little-endian words of `SHA256.iv` at `*out` |
    | `sha_256_block` | 3600 | `SHA256.compress2x32` at `*out`, status `0` |

    The block wrapper saves `x30`, copies the midstate and reaches
    `bl r4s_sha256_compress` in 11 instructions. The proof applies
    `compress_machine_code_correct` for 3586 steps and executes three more
    instructions to return. The two frames occupy 176 bytes below `sp`.
    Witnesses cover arbitrary word inputs, a non-wrapping IV destination,
    and every midstate and pair of big-endian block halves.
  - `SimplicityBin/BitMachinePrims.lean` relates the MSB-first byte array
    to `Spec/BitMachine.lean` through `CellsAt`. Defined cells must agree,
    while padding is unconstrained. In range, `r4s_get_bit` (13 steps)
    stores the selected bit in `*out`, which selects the same branch as
    `BitMachine.exec` at a defined read cursor. `r4s_set_bit` (18) writes
    the low bit of its argument to the cell, agrees with the Spec write
    and preserves every other cell. Both return zero. If `pos / 8 ≥ len`
    both return `ExecError::OutOfBounds` (6) with memory unchanged.
    Witnesses pack arbitrary fitting lists of Spec cells into memory.
  - The same file proves three exports against `Spec/StaticAnalysis.lean`.
    For a saturated `u32` cost, `r4s_is_consensus_cost_valid` (5 steps)
    decides whether `costBound` is at most 4,000,050,000. `r4s_total_frames`
    adds two to `extra_frames` (7) or reports overflow (5).
    `r4s_total_cells` calls `analysis::total_cells` and adds the two
    `TyAt` widths and `extra_cells` (43). When the extra bounds match
    the term, the results equal `totalFrames` and `totalCells`.
    The cell total returns `OutOfBounds` for a short slice (20),
    `InvalidType` for an invalid source index or tag (22 or 26) or target
    index or tag (30 or 34), and `Overflow` for either addition (37 or 40).
    Neither total writes `*out` on error. The cell total uses a 16-byte
    stack frame. Witnesses cover both additions, including a 33-entry
    shared arena whose input and output each have width 2³¹. This exercises
    the raw ABI beyond the Rust constructor limit of 2³¹ − 1 cells.
  - `SimplicityBin/Secp256k1Arith.lean` proves nine linked leaf functions
    against the numerical operations and `SecpJet.eval` in the shared
    `Spec/Jets/Secp256k1Arith.lean`. The ABI takes eight little-endian
    `u32` limbs per input, least significant limb first. All 256-bit inputs
    are allowed, including values at or above the modulus. The proofs track
    carries and borrows across the eight limbs and show that adding the
    modulus complement and selecting by the carry gives the canonical residue.

    | Operation | `r4s_fe_*` steps | `r4s_scalar_*` steps | Stack bytes (field / scalar) |
    | --- | ---: | ---: | ---: |
    | `normalize` | 47 | 58 | 16 / 16 |
    | `negate` | 109 | 127 | 32 / 32 |
    | `add` | 171 | 196 | 160 / 176 |
    | `is_zero` | 50 | 61 | 0 / 0 |
    | `is_odd` | 20 | — | 0 / — |

    Counts include `ret`. The first input address is in `x0`. Unary word
    operations write through `x1`. Addition takes a second input in `x1`
    and writes through `x2`. The Rust ABI requires a distinct mutable output.
    The machine proofs separate the spill area from all buffers and preserve
    memory outside the output and that area. With the loader and exclusive
    output conditions in `Exclusive`, `WordResult.preserved` gives byte equality
    for both image regions and every input. Read-only inputs may coincide.
    `exclusive_pre_satisfiable` realizes arbitrary operands while retaining
    arbitrary initial image bytes. Predicates return exactly zero
    or one in `x0` with memory unchanged. Every proof checks the return PC,
    absence of model errors and preservation of nonvolatile registers, including
    `sp` and `x30`. Each entry has a witness for arbitrary input limbs,
    including independently chosen operands for addition.
  - `SimplicityBin/Secp256k1Mul.lean` proves `r4s_fe_multiply` and
    `r4s_fe_square` against `feMul`, `feSqr` and their typed `SecpJet.eval`
    equations for every pair of inputs or single input, including values
    at or above the field modulus. The ABI matches field addition and
    normalization respectively. The multiply inputs may coincide.

    Each leaf has 194 linked instructions and executes 404 steps including
    return. The 13-step prologue reserves 96 bytes, saves `x19`–`x22` and
    clears a 64-byte product buffer. Each of eight 30-step passes commits
    one low limb, slides the eight-limb window by four bytes and branches
    on the public counter. The 151-step tail uses 2²⁵⁶ ≡ 2³² + 977 modulo
    the field prime. After two folds the high part is at most one. A final
    fold gives a value below twice the prime, so one conditional subtraction
    suffices.

    Both contracts include `Exclusive` and prove `Preserved` alongside the
    numerical result, the typed result and the general memory and register
    frames. This covers the input bytes, both image regions, `x18`–`x30`,
    `sp`, all vector registers and return to the entry link register.
    The witnesses accept arbitrary initial image bytes.
  - `SimplicityBin/Secp256k1Curve.lean` proves the four linked curve operations
    against `Secp` and typed `CoreJet.eval` on arbitrary coordinate limbs.
    Each input in `x0` points to consecutive 32-byte little-endian coordinates
    (X, Y and, for Jacobian points, Z). Predicates return zero or one in
    `x0`. Writers store the exact Jacobian triple through `x1`.

    | Export | Linked instructions | Steps including field calls | Stack bound (bytes) |
    | --- | ---: | ---: | ---: |
    | `r4s_gej_is_infinity` | 2 | 52 | 0 |
    | `r4s_gej_negate` | 15 | 218 | 64 |
    | `r4s_ge_is_on_curve` | 43 | 1,850 | 448 |
    | `r4s_gej_double` | 92 | 74 for Z ≡ 0, otherwise 4,260 | 544 |

    The proofs track live coordinates, temporary field values and saved
    registers across each `bl` and tail call. They check 3/2 and 7 against the
    linked bytes. Doubling at infinity also refines the constant
    `gejInfinity` jet. All paths preserve the input, both image regions,
    `x18`–`x30`, `sp`, vector registers and memory outside the stack bound
    and any output. Each contract has a witness for arbitrary input limbs.
  - `SimplicityBin/Secp256k1Add.lean` proves addition and equivalence for
    arbitrary coordinate limbs, including unreduced and off-curve inputs.
    The input pointers in `x0` and `x1` address disjoint points. Both writers
    store the Z ratio followed by X, Y and Z through `x2`. The proof matches
    all four words to `Secp.addEx` and the triple to the typed `gejAdd` jet.
    Mixed addition lifts the affine point to Z = 1 and calls the same writer.
    It refines both `gejGeAddEx` and `gejGeAdd`. The predicates return the
    `gejEquiv` or `gejGeEquiv` bit in `x0` by testing the Z of −P + Q.

    The step counts include all calls. Columns describe the branch in the
    inner addition, so for equivalence the left operand is −P. An affine
    right operand cannot take the right-infinity branch.

    | Export | Instructions | Left ∞ | Right ∞ | Double | Cancel | General | Stack bound (bytes) |
    | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
    | `r4s_gej_add` | 208 | 266 | 318 | 8,395 | 4,283 | 8,513 | 1,360 |
    | `r4s_gej_add_ge` | 27 | 434 | — | 8,563 | 4,451 | 8,681 | 1,504 |
    | `r4s_gej_equiv` | 25 | 559 | 611 | 8,688 | 4,576 | 8,806 | 1,616 |
    | `r4s_gej_ge_equiv` | 25 | 727 | — | 8,856 | 4,744 | 8,974 | 1,760 |

    The proofs check the linked field constants 0 and 1 and compose the
    field, doubling, negation and addition contracts. They preserve the
    inputs, both image regions, `x18`–`x30`, `sp`, vector registers and all
    memory outside the stack bound and any output. Each entry has a witness
    for arbitrary input limbs. `all_branches` exhibits each reachable path.
  - `just bin-check`: `bin-sync`, then patches LNSym idempotently, runs `lake
    build --wfail`, and replays every `SimplicityBin.*` and `Spec` declaration
    through the kernel from its `.olean` with `lake env leanchecker`. It builds
    `Tools.Audit` and `Tools.Cosim` with `--wfail` and runs `lake exe audit`
    (LNSym's decoder and executor accept every proved instruction word without
    `Unimplemented`/`Illegal`). The audit checks every linked word and
    compares each leaf program with the same addresses in `text_program`.
    It also checks that each of the eleven secp256k1 leaves occupies contiguous
    instruction slots from entry to a single final `ret x30`.
    It kernel-audits every constant of
    `SimplicityBin` and `Spec` against `[propext, Classical.choice,
    Quot.sound]` with no orphan modules, and prints the axioms of each main
    theorem. So `bv_decide`, `native_decide` and `decide +native`, which
    Lean v4.35 records as `<decl>._native.<tactic>.ax_*` axioms, are
    rejected here too. A source lint also rejects
    `debug.skipKernelTC`. CI runs `just bin-check`; it does not execute
    instructions on hardware.
  - `just bin-cosim`: run by hand on an AArch64 host (Apple Silicon, under
    `nix develop`), not in CI. It co-simulates the patched model against the
    host CPU: LNSym's random tests (its `lnsym` executable, 200 per
    instruction class by default), then the directed cases of
    `Tools/Cosim.lean` (every
    `TBZ`/`TBNZ` bit, condition code, extend mode and shift, register 31 in
    each operand position, edge offsets), which also check that the model
    rejects nearby encodings it does not model. Each prints how many tests
    passed, and any mismatch fails the recipe.

  Track B's TCB is LNSym's ISA model (including the patches), the ELF reader
  `Tools/extract_elf.py`, a loader that places `.text` and `.rodata` at their
  linked addresses, and the Lean kernel. LNSym fetches instructions from a `Program` kept apart
  from data memory, so the theorems also assume that the proved code is
  immutable while it runs:
  - the loader maps `.text` read-only and executable, as its single
    `PF_R | PF_X` `PT_LOAD` describes, and nothing writes to it;
  - caller-supplied output buffers, mutable cell arrays and stack frames
    do not overlap `.text` or read-only data.

  `.rodata` is ordinary data memory to LNSym, so `compress`'s precondition
  states its contents and its disjointness from what the call writes; the
  loader maps it read-only, as its `PF_R` `PT_LOAD` describes.

  A proof covers one linked binary, so recompiling with other flags or
  toolchains needs `just bin-extract` and possibly new proofs.
  `sha256::compress` (with its 64-word schedule) still lowers to
  `memset`/`memcpy` libcalls and is not a `bin-abi` symbol; Track B proves
  `sha256::compress_into` instead. `compress_into`, the `Compress` trait and
  the binary-proof helpers in `sha256.rs`, `merkle.rs`, `jets/core.rs` and
  `jets/mod.rs` are `#[cfg(not(hax))]`
  and sit after every extracted function of their files, right above
  `#[cfg(test)]`, so Track A's extraction (including the source spans it
  records) and proofs are unchanged: `just extract` leaves
  `SimplicityCore/Extraction/` byte for byte as it was.
  The eleven function pointers in `jets::secp256k1` refer directly to the
  existing `jets::secp256k1_arith` functions. Bare-metal inlining keeps the
  array operations in the leaf bodies without calls to memory routines.
  In `jets/secp256k1_curve.rs` the extracted jets and the linked ABI share
  formula macros. Only the ABI instantiation uses the field and curve traits.
  The store threshold keeps the 96-byte infinity result inline as twelve
  paired stores.

After changing only handwritten Lean, `lake build --wfail` in the Lean project is
enough. A successful build checks the proofs against the extracted model; it is
not a proof that the model matches the compiled Rust.

## Upgrades

Upgrade Hax, its extractor pins, the Rust toolchain, and the Lean pins together,
then run `just check` with empty caches before accepting the change. Track B
also depends on the Rust nightly: after changing it, run `just bin-extract`
and `just bin-check`. After changing `patches/` or the LNSym pin, also run
`just bin-cosim` on an AArch64 host. Other platforms are not configured.
