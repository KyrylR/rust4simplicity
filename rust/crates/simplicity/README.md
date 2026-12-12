# rust4simplicity

Build, encode and execute Simplicity programs in Rust. The high-level API
uses the Lean-verified `simplicity-core` engine directly. Both crates forbid
unsafe Rust and neither depends on `simplicity-sys`. The high-level API is
outside the verification boundary.

## Getting started

To switch from `simplicity-lang` 0.10.0, change the package name in
`Cargo.toml`. Existing `simplicity` imports stay the same.

```toml
[dependencies]
rust4simplicity = "0.10.0"
```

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

Rust 1.88 or later is required. The crate supports `wasm32-unknown-unknown`
with JavaScript randomness for transaction dependencies.

## Features

Disable default features for Core alone.

| Feature | Enables |
| --- | --- |
| `elements` (default) | Elements jets, transaction environments and policy, plus `bitcoin` |
| `bitcoin` | Bitcoin jets and transaction environments |
| `human_encoding` | Parsing and printing human-readable programs |
| `serde` | Serialization for supported types, including Merkle roots |
| `base64` | Base64 program parsing and display |
| `test-utils` | Dummy transaction environments when `elements` is enabled |

The C FFI is removed and `JetEnvironment` is sealed to the supported jet
families. Returned values and observed frames use zeroes for absent sum
payloads.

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
