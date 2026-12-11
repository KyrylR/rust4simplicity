# rust4simplicity

Rust code for [Simplicity](https://simplicity-lang.org/), written so that its
semantics can be extracted to Lean 4 and proved there.

The pipeline is Rust → [Hax](https://github.com/cryspen/hax) →
[Charon](https://github.com/AeneasVerif/charon) →
[Aeneas](https://github.com/AeneasVerif/aeneas) → Lean 4. Every tool is pinned,
and CI rebuilds the extraction and every proof on each push.

## Layout

| Path | Contents |
| --- | --- |
| `rust/crates/core` | `simplicity-core`: dependency-free, `unsafe`-free Rust |
| `rust/crates/core/proofs/lean` | Lean project: generated `Extraction/`, handwritten `Verification/` |
| `flake.nix` | Dev shell and the `hax-lean` extraction wrapper |
| `formal/README.md` | How the toolchain is pinned and how to upgrade it |

The extraction roots are `simplicity_core::sha256` (FIPS 180-4 SHA-256
compression and the BIP-340 tagged-midstate helpers) and
`simplicity_core::merkle` (TMR, CMR, IMR/IHR, and AMR constructors), both
matching `rust-simplicity` byte for byte.

## Usage

On Apple Silicon macOS with Nix:

```sh
nix develop --command just check   # fmt, build, test, clippy, doc, extract, lake build, hygiene
nix develop --command just lean     # re-extract and build the Lean project only
```

`just verify-hygiene` fails on Aeneas errors, runs a Lean kernel audit over
every constant in `SimplicityCore` (forbidding `axiom`, `opaque`, `sorryAx`,
`Lean.ofReduceBool`, and any axiom outside `[propext, Classical.choice, Quot.sound]`),
and verifies that every non-template `.lean` file is imported and checked.

## License

Licensed under either of [Apache-2.0](LICENSES/Apache-2.0.txt) or
[MIT](LICENSES/MIT.txt), at your option.
