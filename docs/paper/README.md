# Simplicity: A New Language for Blockchains

Russell O'Connor · 2017-12-13 · [arXiv:1711.03028](https://arxiv.org/abs/1711.03028) · [CC BY 4.0 and changes](ATTRIBUTION.md)

[The annotated paper](simplicity.typ) pairs the 2017 text with 51 marked notes.
Click a blue theorem heading or declaration in the PDF to open its Lean 4 source.
For a worked example, follow the [five-minute audit](../../formal/README.md#five-minute-auditor-walkthrough).

## Build the PDF

On Apple Silicon macOS, run `just paper` at the repository root to print the PDF's Nix store path.
The equivalent Nix command is `nix build --no-update-lock-file .#paper --no-link --print-out-paths`.
Add `--rebuild` to compare a fresh build with the stored PDF.

`just paper-check` runs [`check_links.py`](check_links.py) on Lean references, excerpts, and local Markdown links, then compares two warning-free builds with the flake PDF.
To replay the standalone specification separately, run `just spec-check`.

The flake pins Typst 0.15.1 and JuliaMono 0.63.2, and compilation uses no external Typst packages or system fonts.
Appendix A reads [Ty.lean](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Ty.lean) and [Term.lean](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Term.lean) at build time.

## Release files

Download all seven files for one tag from [Releases](https://github.com/KyrylR/rust4simplicity/releases) into one directory.
Verify provenance with `gh attestation verify SHA256SUMS.txt --repo KyrylR/rust4simplicity`, then check the files with `shasum -a 256 -c SHA256SUMS.txt` or `sha256sum -c SHA256SUMS.txt`.

- `simplicity-paper.pdf` links to the tagged sources.
- `simplicity-bin-abi-aarch64-none-softfloat.elf` is the Track B executable checked by `just bin-sync`.
- `simplicity-spec-lean4.tar.gz` contains the standalone specification and licenses.
- The two `.crate` files package the tagged Rust sources, and publishing to crates.io is separate.
- `verification-manifest.txt` lists the revision, tools, and checks.

With Elan installed, unpack and build the Spec archive in a fresh directory.

```sh
tar -xzf simplicity-spec-lean4.tar.gz
cd rust/crates/core/proofs/spec
lake build --wfail SimplicityCore.Spec
```

To test the [release workflow](../../.github/workflows/release.yml) from a clean checkout on Apple Silicon macOS, run `nix develop --no-update-lock-file --command just release-artifacts v0.10.2 /tmp/r4s-release` with a new output directory.
The label sets PDF links while the checkout supplies the files.
A manual run saves `release-dry-run`, whereas only a `v*` tag push attests and publishes the bundle.

## Theorem index

The index links to this revision, while PDF links follow `main` by default.
For a fixed revision, pass `--root . --input repo-url=https://github.com/KyrylR/rust4simplicity/blob/<commit>` to `typst compile`.

| Statement in the paper | Lean 4 result |
| --- | --- |
| [2.1 · Finitary Completeness](simplicity.typ#L382) | [`simplicity_completeness`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Term.lean#L156) |
| [2.2 · Half Adder Correct](simplicity.typ#L468) | [`halfAdder_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/Adders.lean#L29) |
| [2.3 · SHA-256 Correct](simplicity.typ#L526) | [SHA-256 compression only](#theorem-23-sha-256-compression) |
| [3.1 · Correctness of Operational Semantics](simplicity.typ#L753) | [`translate_core_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Translate.lean#L537) · [`translate_never_crashes`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Translate.lean#L530) |
| [3.2 · Static Analysis of Cell Usage](simplicity.typ#L820) | [`program_cellBound_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/StaticAnalysis.lean#L636) |
| [B.1 · Full Adder Correct](simplicity.typ#L1497) | [`fullAdder_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/Adders.lean#L69) |
| [C.1 · Correctness of TCO Operational Semantics](simplicity.typ#L1570) | [`tco_translate_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailComposition.lean#L204) |
| [C.2 · Static Analysis of Cell Usage with TCO](simplicity.typ#L1645) | [`tco_cellBound_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailBounds.lean#L236) · [`tcoTotalCells_admission`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailBounds.lean#L268) |

### Theorem 2.3. SHA-256 compression

For a 16-word block, [`SHA256.compress_eq_schedule_fold`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/SHA256.lean#L183) proves that [`SHA256.compress`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/SHA256.lean#L68) agrees with 64 rounds over the expanded message schedule.
Both tracks verify compression and its block jet.
The paper's 3,274,442-node unshared expression is absent from this repository.

| Implementation | Compression routine | Block jet |
| --- | --- | --- |
| Track A · Extracted Rust | [`compress_refines`](../../rust/crates/core/proofs/lean/SimplicityCore/Verification/Sha256.lean#L372) | [`jet_sha_256_block_refines`](../../rust/crates/core/proofs/lean/SimplicityCore/Verification/Jets.lean#L896) |
| Track B · Linked AArch64 | [`compress_machine_code_correct`](../../rust/crates/core/proofs/lean-bin/SimplicityBin/Sha256Compress.lean#L466) | [`r4s_jet_sha_256_block_correct`](../../rust/crates/core/proofs/lean-bin/SimplicityBin/CoreJets.lean#L377) |

### Other proof boundaries

The Appendix C proofs apply to core terms.
The [high-level spend evaluator](../../rust/crates/simplicity/src/bit_machine/trace.rs) is outside both verification tracks.
The full principal-typing theorem remains open.
