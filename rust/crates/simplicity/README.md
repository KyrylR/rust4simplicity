# rust4simplicity

Build, encode, prune, and execute Simplicity programs in safe Rust. The crate runs on the
Lean-verified `simplicity-core` engine with `#![forbid(unsafe_code)]` and no `simplicity-sys`
dependency. The high-level API — including its tail-call spend evaluator
([`src/bit_machine/trace.rs`](src/bit_machine/trace.rs)) — sits outside the Lean extraction
boundary.

## Getting Started

`rust4simplicity` `0.10.0` is a drop-in replacement for the safe Rust API of `simplicity-lang`
`0.10.0`: change the dependency name in `Cargo.toml` and keep existing `use simplicity::...`
imports.

```toml
[dependencies]
rust4simplicity = "0.10.0"
```

Differences from upstream `simplicity-lang` `0.10.0`:

- C FFI (`simplicity-sys`) is removed (`#![forbid(unsafe_code)]`).
- `JetEnvironment` is sealed to the supported jet families (`Core`, `Bitcoin`, `Elements`).
- Returned values and observed frames zero-pad absent sum payloads.
- Minimum supported Rust version is **1.88** (`wasm32-unknown-unknown` is supported using
  JavaScript randomness for transaction dependencies).

### Quick Example

Decode and run the one-byte `unit` program with an empty witness:

```rust
use simplicity::jet::{Core, CoreEnv};
use simplicity::{BitIter, BitMachine, RedeemNode, Value};

let program = BitIter::from(&[0x24][..]);
let witness = BitIter::from(&[][..]);
let program = RedeemNode::decode::<_, _, Core>(program, witness).unwrap();
let mut machine = BitMachine::for_program(&program).unwrap();
let output = machine.exec(&program, &CoreEnv::new()).unwrap();
assert_eq!(output, Value::unit());
```

### Execution vs. Consensus Spend Verification

- **`BitMachine::exec` / `exec_with_tracker`** executes a decoded `RedeemNode` via
  `simplicity-core` (falling back to `trace.rs` for frame callbacks or fail/assert diagnostics),
  without checking tapleaf commitments, consensus weight budgets, or branch coverage.
- **`BitcoinEnv::verify_spend` / `ElementsEnv::verify_spend`** perform consensus spend validation:
  script CMR match, `1 -> 1` arrow, canonical sharing, consensus memory/budget/minimum-cost
  admission, tail-call execution, and full branch coverage. Callers must still independently
  authenticate the Taproot control block.

## Features

Disable default features for `Core` alone.

| Feature | Enables |
| --- | --- |
| `elements` (default) | Elements jets, transaction environments and policy, plus `bitcoin` |
| `bitcoin` | Bitcoin jets and transaction environments |
| `human_encoding` | Parsing and printing human-readable programs |
| `serde` | Serialization for supported types, including Merkle roots |
| `base64` | Base64 program parsing and display |
| `test-utils` | Dummy transaction environments when `elements` is enabled |

## License

Original contributions are licensed under [MIT](LICENSES/MIT.txt) or
[Apache-2.0](LICENSES/Apache-2.0.txt), at your option. The Rust API and tests
derive from [rust-simplicity 0.10.0](https://github.com/BlockstreamResearch/rust-simplicity/tree/2ed747435aae3702167828fd6d4f109751b44cf2)
and retain the upstream [CC0-1.0 dedication](LICENSES/rust-simplicity-CC0-1.0.txt).

The binary fixtures are the unmodified program byte arrays from the
[MIT-licensed](LICENSES/libsimplicity-MIT.txt) libsimplicity test vectors at
[`4e0beb59`](https://github.com/BlockstreamResearch/simplicity/tree/4e0beb5947b7e75ee7974d82a1447e89a0b4b5d6),
as vendored in that release. Both have empty witnesses.

| Fixture | C source and array |
| --- | --- |
| `src/node/ctx8_4809.bin` | `ctx8Unpruned.c`, `ctx8Unpruned` |
| `src/node/ctx8_5015.bin` | `ctx8Pruned.c`, `ctx8Pruned` |
