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

## Lean project

`rust/crates/core/proofs/lean/SimplicityCore/` holds:

- `Extraction/`: regenerated on every run and committed; CI fails if it drifts.
- `Assumptions/`: seeded once by hax, then handwritten. Models of external
  definitions live here; it is currently header-only.
- `Verification/`: handwritten proofs. hax never touches it.

After changing only handwritten Lean, `lake build --wfail` in the Lean project is
enough. A successful build checks the proofs against the extracted model; it is
not a proof that the model matches the compiled Rust.

## Upgrades

Upgrade Hax, its extractor pins, the Rust toolchain, and the Lean pins together,
then run `just check` with empty caches before accepting the change. Other
platforms are not configured.
