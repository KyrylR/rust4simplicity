# Simplicity: A New Language for Blockchains

Russell O'Connor · 2017-12-13 · [arXiv:1711.03028](https://arxiv.org/abs/1711.03028) · [CC BY 4.0 and changes](ATTRIBUTION.md)

[The annotated paper](simplicity.typ) pairs the 2017 text with 51 marked notes.
Click a blue theorem heading or declaration in the PDF to open its Lean 4 source.
For a worked example, follow the [five-minute audit](../../formal/README.md#five-minute-auditor-walkthrough).

## Build the PDF

Run `just paper` from the repository root on Apple Silicon macOS. It prints the path to the
PDF in the Nix store. With Nix alone, run `nix build --no-update-lock-file .#paper --no-link --print-out-paths`.
Add `--rebuild` to the Nix command to recompile and check the result against the stored output.
Run `just paper-check` to validate Lean declaration links, excerpts, and local Markdown links
with [`check_links.py`](check_links.py). It compares two warning-free builds with the flake PDF.

The flake pins Typst 0.15.1 and JuliaMono 0.63.2. Compilation uses no external Typst packages
or system fonts. Appendix A reads [Ty.lean](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Ty.lean)
and [Term.lean](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Term.lean) at build time.
Run `just spec-check` separately to build and replay the standalone specification.

## Release files

For a tagged revision, download all seven files from [Releases](https://github.com/KyrylR/rust4simplicity/releases)
into one directory. Run `shasum -a 256 -c SHA256SUMS.txt` or `sha256sum -c SHA256SUMS.txt`.
To check provenance, run `gh attestation verify SHA256SUMS.txt --repo KyrylR/rust4simplicity`.

- `simplicity-paper.pdf` links to the tagged sources.
- `simplicity-bin-abi-aarch64-none-softfloat.elf` is the Track B executable checked by `just bin-sync`.
- `simplicity-spec-lean4.tar.gz` contains the standalone specification and licenses.
- The two `.crate` files are Cargo packages from the tagged commit. A GitHub release does not publish to crates.io.
- `verification-manifest.txt` lists the revision, tools, and checks.

To build the specification with Elan installed, unpack it in an empty directory and run

```sh
tar -xzf simplicity-spec-lean4.tar.gz
cd rust/crates/core/proofs/spec
lake build --wfail SimplicityCore.Spec
```

To test the [release workflow](../../.github/workflows/release.yml) locally, run
`nix develop --no-update-lock-file --command just release-artifacts v0.10.0 /tmp/r4s-release`
from a clean checkout on Apple Silicon macOS. Choose a new output directory. The label
sets the PDF links while the checkout supplies the files. A manual workflow run saves
the bundle as `release-dry-run`. Only a `v*` tag push attests and publishes the files.

## Theorem index

Lean line numbers match this repository revision. PDF links follow `main` by default.
To target a fixed revision when compiling directly, pass
`--root . --input repo-url=https://github.com/KyrylR/rust4simplicity/blob/<commit>` to `typst compile`.

| Statement in the paper | Lean 4 result |
| --- | --- |
| [2.1 · Finitary Completeness](simplicity.typ#L382) | [`simplicity_completeness`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Term.lean#L158) |
| [2.2 · Half Adder Correct](simplicity.typ#L468) | [`halfAdder_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/Adders.lean#L29) |
| [2.3 · SHA-256 Correct](simplicity.typ#L526) | [SHA-256 compression only](#theorem-23-sha-256-compression) |
| [3.1 · Correctness of Operational Semantics](simplicity.typ#L753) | [`translate_core_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Translate.lean#L604) · [`translate_never_crashes`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Translate.lean#L596) |
| [3.2 · Static Analysis of Cell Usage](simplicity.typ#L820) | [`program_cellBound_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/StaticAnalysis.lean#L697) |
| [B.1 · Full Adder Correct](simplicity.typ#L1497) | [`fullAdder_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/Adders.lean#L70) |
| [C.1 · Correctness of TCO Operational Semantics](simplicity.typ#L1570) | [`Simplicity.Paper.tco_translate_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailComposition.lean#L203) |
| [C.2 · Static Analysis of Cell Usage with TCO](simplicity.typ#L1645) | [`Simplicity.Paper.tco_cellBound_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailBounds.lean#L232) · [`Simplicity.Paper.tcoTotalCells_admission`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailBounds.lean#L265) |

### Theorem 2.3. SHA-256 compression

The proofs cover the compression function and its block jet. The repository does
not include the paper's 3,274,442-node unshared Simplicity expression.

For a block of 16 words,
[`SHA256.compress_eq_schedule_fold`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/SHA256.lean#L177)
shows that [`SHA256.compress`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/SHA256.lean#L61)
agrees with 64 rounds over the expanded message schedule.

| Implementation | Compression routine | Block jet |
| --- | --- | --- |
| Track A · Extracted Rust | [`compress_refines`](../../rust/crates/core/proofs/lean/SimplicityCore/Verification/Sha256.lean#L286) | [`jet_sha_256_block_refines`](../../rust/crates/core/proofs/lean/SimplicityCore/Verification/Jets.lean#L670) |
| Track B · Linked AArch64 | [`compress_machine_code_correct`](../../rust/crates/core/proofs/lean-bin/SimplicityBin/Sha256Compress.lean#L500) | [`r4s_jet_sha_256_block_correct`](../../rust/crates/core/proofs/lean-bin/SimplicityBin/CoreJets.lean#L353) |

### Other proof boundaries

The Appendix C proofs apply to core terms. The [high-level spend evaluator](../../rust/crates/simplicity/src/bit_machine/trace.rs)
is outside both verification tracks. The full principal-typing theorem remains open.
