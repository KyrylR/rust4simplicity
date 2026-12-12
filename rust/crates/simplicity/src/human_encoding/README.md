# Simplicity Human-Readable Encoding

This module parses and prints commitment-time Simplicity programs — unpruned DAG forests without
embedded witness values. After parsing into a `Forest`, witnesses and disconnected branches can be
populated via `Forest::try_to_witness_node` (or `NamedCommitNode::try_to_construct_node`).

## Syntax

The lexer and parser live in [`parse/ast.rs`](parse/ast.rs).

- **Comments:** `--` through the next newline.
- **Whitespace:** spaces, tabs, and newlines separate tokens and are otherwise insignificant.
- **Top-level items:** self-delimiting **definitions** and **type ascriptions** (no semicolons;
  newlines between items are conventional):

  ```text
  NAME := EXPRESSION
  NAME : TYPE -> TYPE
  NAME := EXPRESSION : TYPE -> TYPE
  ```

### Identifiers and Reserved Words

A `NAME` matches `[a-zA-Z_\-.'][0-9a-zA-Z_\-.']*` (alphanumerics, `-`, `_`, `'`, `.`, not starting
with a digit), excluding:

- combinator keywords: `assertl`, `assertr`, `case`, `comp`, `const`, `disconnect`, `drop`, `fail`,
  `iden`, `injl`, `injr`, `pair`, `take`, `unit`, `witness`;
- jet tokens matching `jet_[a-z0-9_]+`.

For expression definitions, `_` and any identifier starting with `prim` are also disallowed.

### Expressions

An `EXPRESSION` is one of:

- `NAME` (reference to a defined expression);
- `HOLE` (`?NAME`, with optional whitespace after `?`);
- `unit`, `iden`, or `witness`;
- `injl`, `injr`, `take`, or `drop` followed by one `EXPRESSION`;
- `case`, `comp`, or `pair` followed by two `EXPRESSION`s;
- `disconnect EXPRESSION ?NAME` (parsed as two expressions; semantic checking requires the right
  child to be a `?NAME` hole);
- `assertl EXPRESSION CMR` or `assertr CMR EXPRESSION`;
- `jet_<name>`, where `<name>` belongs to the active `Core`, `Bitcoin`, or `Elements` jet catalog
  generated at build time ([`build.rs`](../../build.rs));
- `const VALUE`, where `VALUE` has a positive power-of-two bit length up to `2^31`;
- `fail ENTROPY`;
- `( EXPRESSION )` (optional grouping; expressions are prefix-unambiguous).

### CMRs, Values, and Entropy

- **`CMR`:** either `#{ EXPRESSION }` (replaced by that expression's commitment Merkle root) or `#`
  followed by **64 hexadecimal digits (32 bytes)** (`[a-fA-F0-9]{64}`).
- **`VALUE`:**
  - binary literal `0b[01]+` (1 bit per digit);
  - lowercase hex literal `0x[0-9a-f]+` (4 bits per digit);
  - `_` (empty 0-bit literal; accepted by the literal parser, then rejected by `const` and `fail`
    length checks).
- **Constant words (`const VALUE`):** bit length must be a positive power of two (`1, 2, 4, ...,
  2^31`). Equivalent to a balanced tree of `pair`s over `injl unit` (0) and `injr unit` (1).
- **`ENTROPY` (`fail VALUE`):** a `VALUE` of **128 to 512 bits inclusive**. Bits are packed
  MSB-first and zero-padded on the right to 512 bits (64 bytes).

### Types

A `TYPE` is one of:

- `_` (unconstrained type bound);
- `NAME` (named type variable; repeated names unify to the same type within a definition);
- `1` (unit) or `2` (bit, `1 + 1`);
- `2^n`, a single token with no internal whitespace or punctuation, where `n` is a power of two up
  to `512` (`2^1` through `2^512`);
- `TYPE?` (shorthand for `1 + TYPE`, matching type `Display`);
- `( TYPE )`;
- `TYPE + TYPE` (sum) or `TYPE * TYPE` (product).

**Precedence:** `?` binds most tightly (`2? * 2^2` is `(1 + 2) * 2^2`). Binary `+` and `*` have
equal precedence and are left-associative; use parentheses when mixing them.

### Parser Limits

- **Inline nesting depth:** up to `256` nested inline expressions or parenthesized types
  (`MAX_DEPTH`). Named definitions are resolved iteratively and do not count toward inline nesting.
- **Type operator chains:** up to `8,192` chained `+`, `*`, or `?` operators per type
  (`MAX_TYPE_CHAIN`).

## Namespaces and Semantics

- **Three independent namespaces:** expression `NAME`s, `?NAME` `HOLE`s, and type variable `NAME`s
  do not collide with one another.
- **Definitions:** every referenced expression name must have exactly one definition and no cyclic
  references. A name may carry multiple `NAME : TYPE -> TYPE` ascriptions. Multiple unreferenced
  roots form a DAG forest.
- **Witness and disconnect uniqueness:** within any root DAG, each `witness` or `disconnect` node
  may occur along at most one path from the root.
- **Holes (`?NAME`):**
  - As the right child of `disconnect`, `?NAME` names the disconnected branch (populated later by
    name from the forest/map). Any non-hole right child is an error.
  - Anywhere else, `?NAME` acts as a typed placeholder whose inferred arrow is reported if you
    attempt to finalize or compute a commitment for the incomplete program.
- **Special role of `main`:**
  - An expression named `main` implicitly carries the program type ascription `1 -> 1`.
  - Converting a forest into a witness/construct program requires a `main` root.
  - Inside `main`, type inference completes and free type variables default to `1` **before** type
    ascriptions are checked, so ascriptions act purely as checks and cannot alter inferred types.
    Outside `main`, ascriptions are applied during inference before free variables default to `1`.
