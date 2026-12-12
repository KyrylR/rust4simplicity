# Simplicity: A New Language for Blockchains

Russell O'Connor · 2017-12-13 · [arXiv:1711.03028](https://arxiv.org/abs/1711.03028) · [CC BY 4.0 and changes](ATTRIBUTION.md)

[The annotated paper](simplicity.typ) pairs the 2017 text with 51 marked notes.
Click a blue theorem heading or declaration in the PDF to open its Lean 4 source.
For a worked example, follow the [five-minute audit](../../formal/README.md#five-minute-auditor-walkthrough).

## Build the PDF

Run `just paper` from the repository root on Apple Silicon macOS. It prints the path to the
PDF in the Nix store. With Nix alone, run `nix build --no-update-lock-file .#paper --no-link --print-out-paths`.
Add `--rebuild` to the Nix command to recompile and check the result against the stored output.
Run `just paper-check` to validate all Lean declaration links, excerpts, and Markdown links
with [`check_links.py`](check_links.py) and verify a deterministic, warning-free rebuild.

The flake pins Typst 0.15.1 and JuliaMono 0.63.2. Compilation uses no external Typst packages
or system fonts. Appendix A reads [Ty.lean](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Ty.lean)
and [Term.lean](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Term.lean) at build time.
Run `just spec-check` separately to build and replay the standalone specification.

## Theorem index

Lean line numbers match this repository revision. PDF links follow `main` by default.
To target a fixed revision when compiling directly, pass
`--root . --input repo-url=https://github.com/KyrylR/rust4simplicity/blob/<commit>` to `typst compile`.

| Statement in the paper | Lean 4 result |
| --- | --- |
| [2.1 · Finitary Completeness](simplicity.typ#L382) | [`simplicity_completeness`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Term.lean#L158) |
| [2.2 · Half Adder Correct](simplicity.typ#L468) | [`halfAdder_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/Adders.lean#L18) |
| [2.3 · SHA-256 Correct](simplicity.typ#L526) | **Compression only** · [`SHA256.compress`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/SHA256.lean#L61) · [`SHA256.compress_eq_schedule_fold`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/SHA256.lean#L177) · [`compress_refines`](../../rust/crates/core/proofs/lean/SimplicityCore/Verification/Sha256.lean#L286) · [`jet_sha_256_block_refines`](../../rust/crates/core/proofs/lean/SimplicityCore/Verification/Jets.lean#L657) · [`compress_machine_code_correct`](../../rust/crates/core/proofs/lean-bin/SimplicityBin/Sha256Compress.lean#L500) · [`r4s_jet_sha_256_block_correct`](../../rust/crates/core/proofs/lean-bin/SimplicityBin/CoreJets.lean#L353) |
| [3.1 · Correctness of Operational Semantics](simplicity.typ#L753) | [`translate_core_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Translate.lean#L860) · [`translate_never_crashes`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Translate.lean#L852) |
| [3.2 · Static Analysis of Cell Usage](simplicity.typ#L820) | [`program_cellBound_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/StaticAnalysis.lean#L697) |
| [B.1 · Full Adder Correct](simplicity.typ#L1495) | [`fullAdder_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/Adders.lean#L40) |
| [C.1 · Correctness of TCO Operational Semantics](simplicity.typ#L1568) | [`Simplicity.Paper.tco_translate_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailComposition.lean#L108) |
| [C.2 · Static Analysis of Cell Usage with TCO](simplicity.typ#L1643) | [`Simplicity.Paper.tco_cellBound_correct`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailBounds.lean#L95) · [`Simplicity.Paper.tcoTotalCells_admission`](../../rust/crates/core/proofs/lean/SimplicityCore/Spec/Paper/TailBounds.lean#L114) |

**Theorem 2.3** has a narrower correspondence. Lean verifies SHA-256 compression,
its Rust and jet implementations, and the linked AArch64 routine. The original
3,274,442-node unshared expression is absent.

The Appendix C proofs apply to core terms. The [high-level spend evaluator](../../rust/crates/simplicity/src/bit_machine/trace.rs)
is outside both verification tracks. The full principal-typing theorem remains open.
