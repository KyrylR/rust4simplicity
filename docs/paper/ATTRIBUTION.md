# Attribution and changes

[**Simplicity: A New Language for Blockchains**](https://arxiv.org/abs/1711.03028) by **Russell O'Connor** (roconnor@blockstream.com), dated **2017-12-13**, arXiv:1711.03028. The author made the [original paper](https://arxiv.org/pdf/1711.03028) available under the [Creative Commons Attribution 4.0 International License (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).

The [annotated Typst edition](simplicity.typ) adapts the [arXiv source](https://arxiv.org/src/1711.03028), specifically `Simplicity-arXiv-2017.tex` and its accompanying `.bbl`. The paper and the editorial contributions to this edition are distributed under **CC BY 4.0**. Retain this credit, source and license information, identify changes and preserve indications of earlier modifications when sharing an adaptation. See the [license terms, including §3(a)(1)(B) and the §5 disclaimer](https://creativecommons.org/licenses/by/4.0/legalcode). No endorsement by the author is implied.

**Code license.** The repository's [MIT OR Apache-2.0](../../LICENSE) licensing applies separately to the repository code, including the Lean excerpts in Appendix A. See the [MIT](../../LICENSES/MIT.txt) and [Apache-2.0](../../LICENSES/Apache-2.0.txt) texts. The code license does not apply to O'Connor's paper.

## Changes from the 2017 edition

- Added credit and navigation, identified the source revision for declaration links, and marked editorial passages **[Lean 4 / Modern Simplicity Note]**. The first-person discussion, examples, plans, and eight numbered theorem statements belong to the original paper. Dates and predictions there describe the original setting.
- Replaced the abstract's formalization sentence, proof reports and related footnote, library references, and the proposed Coq, VST and CompCert verification path with the corresponding Lean results and boundaries. Replaced Appendix A's external Coq listing with excerpts from the type and term modules. The excerpts include modern constructors, their exclusion from the core and the total core evaluator.
- Added notes on word indexing, encoding, machine states, bounds, jet catalogs and CTX8 sizing. Distinguished modern tagged midstates, unary block order, typed roots, failure entropy, delegation, maximal sharing, pruning, transaction digests and Schnorr checks from the original equations and examples.
- Distinguished the compression and implementation results from the historical SHA-256 expression, supported multiplication jets from a general circuit proof, and concrete inference from principal typing. Delimited Rust source and linked AArch64 coverage and distinguished the optimized translation proofs from the high-level spend evaluator.
- Retained all 32 bibliography entries in their original order, including the four no longer cited in the adapted prose. Entry 2 retains the source's truncated title.
- Consolidated the earlier TeX and Markdown editions into a single Typst source. Retypeset the equations, rules, figures, frame table, and footnote. Linked theorem headings and declaration names to Lean source lines, including the machine instruction transitions. Appendix A now reads its excerpts directly from the repository at compile time.

See the [theorem index](README.md#theorem-index) for the Lean 4 correspondence checked against this repository revision.
