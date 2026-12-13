# Human-readable Simplicity

Enable the `human_encoding` feature to parse and print programs before witnesses and disconnected branches are supplied.
A minimal program is `main := unit : 1 -> 1`.

`Forest::parse::<Core>` reads a set of named program graphs.
Use `Forest::string_serialize` to print them and `Forest::try_to_witness_node` to populate the `main` root.
To populate a specific node, use `NamedCommitNode::try_to_construct_node`.

## Syntax

The [parser](parse/ast.rs) accepts definitions, type annotations, or both together.

```text
NAME := EXPRESSION
NAME : TYPE -> TYPE
NAME := EXPRESSION : TYPE -> TYPE
```

Spaces, tabs, and line breaks separate tokens, and items need no terminator.
A comment starts with `--` and runs to the end of the line.

### Names

A `NAME` matches `[a-zA-Z_\-.'][0-9a-zA-Z_\-.']*`.
The following names are reserved.

- `assertl`, `assertr`, `case`, `comp`, `const`, `disconnect`, `drop`, `fail`, `iden`, `injl`, `injr`, `pair`, `take`, `unit`, `witness`
- Jet tokens matching `jet_[a-z0-9_]+`

Top-level names also exclude `_` and names beginning with `prim`.
Expression names, hole names, and type variables occupy separate namespaces.

### Expressions

Operators precede their arguments and parentheses are optional.
In the table, `a` and `b` stand for expressions.

| Form | Meaning |
| --- | --- |
| `NAME` | Reference a definition |
| `unit`, `iden`, `witness` | Unit, identity, or a witness supplied later |
| `injl a`, `injr a`, `take a`, `drop a` | One child |
| `case a b`, `comp a b`, `pair a b` | Two children |
| `disconnect a ?NAME` | Supply the right branch later by name, which must be a hole |
| `?NAME` | Typed hole with optional whitespace after `?` |
| `assertl a CMR`, `assertr CMR a` | Commit to a hidden branch |
| `jet_<name>` | A jet in the selected Core, Bitcoin, or Elements [catalog](../../build.rs) |
| `const VALUE` | A constant word |
| `fail VALUE` | Failure with entropy |

A `CMR` is `#` immediately followed by 64 hexadecimal digits, or `#{ EXPRESSION }` to compute the commitment Merkle root of an expression.

A `VALUE` is binary (`0b[01]+`) or lowercase hexadecimal (`0x[0-9a-f]+`), contributing one or four bits per digit.
The empty literal `_` fails both length checks.

- `const` requires a power of two from 1 through `2^31` bits.
- `fail` requires 128 to 512 bits inclusive, packed most significant first and padded on the right with zeros to 512 bits.

### Types

- `1` is unit and `2` is a bit (`1 + 1`).
- `2^n` is a single token whose exponent must be a power of two from 1 through 512.
- `_` leaves that side of an arrow unconstrained, and each occurrence of a type name creates a fresh variable even when the same name appears twice.
- `A + B` is a sum, `A * B` is a product, and `A?` abbreviates `1 + A`.

Postfix `?` binds first.
**`+` and `*` have equal precedence and group left to right**, as in upstream `rust-simplicity` 0.10.0.
For example, `1 + 2 * 2?` means `(1 + 2) * (1 + 2)`.
Write `1 + (2 * 2?)` to group the product first.

### Parser limits

Inline expressions and parenthesized types start at depth zero, and the parser rejects depth 256 (`MAX_DEPTH`).
References to named definitions do not increase inline depth.
At each parenthesis level, a chain can contain up to 8,191 binary operators, and each atom can separately take up to 8,191 postfix `?` operators (`MAX_TYPE_CHAIN` is exclusive).

## Resolution and type checking

Each referenced expression must have one definition, and cycles are invalid.
A name can have several type annotations, and unreferenced definitions become roots of the forest.

Within a root, at most one path may reach each `witness` or `disconnect` node.
Use holes for disconnected branches, since an unfilled hole elsewhere can produce a type diagnostic during finalization.

For the `main` root, each unannotated side of the arrow defaults to `1`, and explicit annotations check the inferred types after free variables default to `1`.
For other roots, annotations constrain inference before defaulting.
Spend verification requires `1 -> 1` even if the parser accepts a different arrow.
