# rust4simplicity

Build, encode, prune, and execute Simplicity programs in safe Rust.
The [Lean proofs](https://github.com/KyrylR/rust4simplicity/blob/main/formal/README.md) cover the `simplicity-core` engine.
The high-level API and its [tail-call spend evaluator](src/bit_machine/trace.rs) are outside their scope.

## Getting started

With Rust 1.88 or later, add this dependency to `Cargo.toml`.

```toml
[dependencies]
rust4simplicity = "0.10.2"
```

When migrating from `simplicity-lang` 0.10.0, replace that dependency and keep your `use simplicity::...` imports.
This crate forbids unsafe Rust and drops `simplicity-sys`.

- Only `CoreEnv`, `BitcoinEnv`, and `ElementsEnv` implement the sealed `JetEnvironment` trait.
- Returned values and observed frames zero-pad absent sum payloads.
- On `wasm32-unknown-unknown`, transaction dependencies use JavaScript randomness.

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

**Run a program** with `BitMachine::exec` or `exec_with_tracker` on a decoded `RedeemNode`.
The core engine handles ordinary execution, while frame callbacks and fail/assert diagnostics use the high-level evaluator.
Neither method checks the commitment, spend budget, or branch coverage.

**Verify a spend** with `BitcoinEnv::verify_spend` or `ElementsEnv::verify_spend`.
Both check the script commitment, `1 -> 1` arrow, canonical sharing, and memory and cost limits, then execute with tail calls and check full branch coverage.
**Authenticate the Taproot control block separately.**

## Features

Set `default-features = false` to use Core alone.

| Feature | Enables |
| --- | --- |
| `elements` (default) | Elements jets, transaction environments, policies, and `bitcoin` |
| `bitcoin` | Bitcoin jets and transaction environments |
| `human_encoding` | Parsing and printing [human-readable programs](src/human_encoding/README.md) |
| `serde` | Serialization for supported types, including Merkle roots |
| `base64` | Base64 program parsing and display |
| `test-utils` | Dummy transaction environments when `elements` is enabled |

## License

Original contributions are licensed under [MIT](LICENSES/MIT.txt) or [Apache-2.0](LICENSES/Apache-2.0.txt), at your option.
The Rust API and tests derive from [rust-simplicity 0.10.0](https://github.com/BlockstreamResearch/rust-simplicity/tree/2ed747435aae3702167828fd6d4f109751b44cf2) and retain the upstream [CC0-1.0 dedication](LICENSES/rust-simplicity-CC0-1.0.txt).

The binary fixtures are the unmodified program byte arrays from the [MIT-licensed](LICENSES/libsimplicity-MIT.txt) libsimplicity test vectors at [`4e0beb59`](https://github.com/BlockstreamResearch/simplicity/tree/4e0beb5947b7e75ee7974d82a1447e89a0b4b5d6), as vendored in that release.
Both have empty witnesses.

| Fixture | C source and array |
| --- | --- |
| `src/node/ctx8_4809.bin` | `ctx8Unpruned.c`, `ctx8Unpruned` |
| `src/node/ctx8_5015.bin` | `ctx8Pruned.c`, `ctx8Pruned` |
