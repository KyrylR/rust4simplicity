# rust4simplicity

Build, encode, prune, and execute Simplicity programs in safe Rust. The crate runs on the
Lean-verified `simplicity-core` engine. The high-level API, including its
[tail-call spend evaluator](src/bit_machine/trace.rs), is outside the
[Lean proofs](https://github.com/KyrylR/rust4simplicity/blob/main/formal/README.md).

## Getting started

Use Rust 1.88 or later. To migrate from `simplicity-lang` 0.10.0, change the dependency in
`Cargo.toml` and keep your `use simplicity::...` imports.

```toml
[dependencies]
rust4simplicity = "0.10.0"
```

The crate forbids unsafe Rust and removes the `simplicity-sys` dependency. Two changes can
affect existing callers.

- `JetEnvironment` is sealed to `Core`, `Bitcoin`, and `Elements`.
- Returned values and observed frames zero-pad absent sum payloads.

On `wasm32-unknown-unknown`, transaction dependencies use JavaScript randomness.

### Quick example

Decode and run the one-byte `unit` program with an empty witness.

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

### Execution and spend verification

Use `BitMachine::exec` or `exec_with_tracker` to run a decoded `RedeemNode`. These methods use
the core engine, with the high-level evaluator handling frame callbacks and fail/assert
diagnostics. They skip commitment, spend budget, and branch coverage checks.

Use `BitcoinEnv::verify_spend` or `ElementsEnv::verify_spend` to check the script commitment,
`1 -> 1` arrow, canonical sharing, memory limits, cost bounds, and full branch coverage.
These methods execute with tail calls. **Callers must authenticate the Taproot control block.**

## Features

Set `default-features = false` to use Core alone.

| Feature | Enables |
| --- | --- |
| `elements` (default) | Elements jets, transaction environments and policy, plus `bitcoin` |
| `bitcoin` | Bitcoin jets and transaction environments |
| `human_encoding` | Parsing and printing [human-readable programs](src/human_encoding/README.md) |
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
