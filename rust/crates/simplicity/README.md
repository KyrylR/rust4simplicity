# simplicity-lang

The high-level crate uses the verified Rust engine directly. The C FFI has
been removed and `JetEnvironment` is sealed to the supported jet families.
Returned values and observed frames use zeroes for absent sum payloads.

Original contributions use the workspace license, MIT OR Apache-2.0.
The Rust API and tests derive from `rust-simplicity` 0.10.0 at
`2ed747435aae3702167828fd6d4f109751b44cf2`. The upstream material retains
its CC0-1.0 public-domain dedication.

The binary fixtures are the unmodified program byte arrays from the
MIT-licensed libsimplicity test vectors at `4e0beb5947b7e75ee7974d82a1447e89a0b4b5d6`,
as vendored in that release. Both have empty witnesses.

| Fixture | C source and array |
| --- | --- |
| `src/node/ctx8_4809.bin` | `ctx8Unpruned.c`, `ctx8Unpruned` |
| `src/node/ctx8_5015.bin` | `ctx8Pruned.c`, `ctx8Pruned` |
