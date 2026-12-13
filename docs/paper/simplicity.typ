// Adapted from Russell O'Connor, arXiv:1711.03028 (CC BY 4.0).
// See ATTRIBUTION.md for changes and the separate license for the Lean excerpts.
#let repo = sys.inputs.at("repo-url", default: "https://github.com/KyrylR/rust4simplicity/blob/main")
#let ink = rgb("#1b2939")
#let accent = rgb("#006265")
#let blue = rgb("#124f88")
#let title = "Simplicity: A New Language for Blockchains"
#set document(title: title, author: "Russell O'Connor")
#set page(
  paper: "a4", margin: (x: 25mm, top: 23mm, bottom: 22mm),
  header: context if counter(page).get().first() > 1 {
    set text(size: 9pt, fill: accent)
    [#smallcaps[Simplicity] #h(1fr) Russell O'Connor #h(0.6em) · #h(0.6em) 2017]
    line(length: 100%, stroke: 0.45pt + accent)
  },
  numbering: "1",
)
#set text(font: "Libertinus Serif", size: 11pt, fill: ink)
#set par(justify: true, leading: 0.57em, spacing: 0.78em)
#show raw: set text(font: "JuliaMono", size: 0.86em, features: ("calt": 0))
#show link: set text(fill: blue)
#show ref: set text(fill: blue)
#show heading: set text(fill: ink)
#show heading.where(level: 1): set text(fill: accent, size: 16pt)
#show figure.caption: set text(size: 10pt)
#set figure.caption(separator: [. ])

// The license is section zero. After section six, use letters for the appendices.
#let section(n) = if n < 8 { str(n - 1) } else { numbering("A", n - 7) }
#let section-number(n, ..sub) = (section(n), ..sub.pos()).map(str).join(".") + " ·"
#set heading(numbering: section-number)
#let theorems = figure.where(kind: "theorem")
#show heading.where(level: 1): it => {
  counter(theorems).update(0)
  it
}
#let theorem(prefix, name, body) = figure(
  body, kind: "theorem", supplement: [Theorem], caption: name,
  numbering: n => prefix + "." + str(n),
)
#show theorems: it => block(
  width: 100%, stroke: (top: 0.7pt + ink, bottom: 0.4pt + ink),
  inset: (y: 8pt), breakable: false,
)[
  #set align(left)
  // Reuse the labeled declaration link in the corresponding note.
  #context {
    let proof = query(label("lean-" + str(it.label))).first()
    link(proof.dest, strong(it.caption))
  }
  #parbreak()
  #it.body
]

#let lean(path, ..entries) = {
  let items = entries.pos()
  assert(items.len() >= 2 and calc.rem(items.len(), 2) == 0, message: "lean expects (line, label) pairs")
  let links = range(0, items.len(), step: 2).map(i =>
    link(repo + "/rust/crates/core/proofs/" + path + "#L" + str(items.at(i)),
      box(text(font: "JuliaMono", size: 8pt, ligatures: false, items.at(i + 1))))
  )
  if links.len() == 1 { links.first() } else { links.join([~· ]) }
}
#let note(body) = block(
  width: 100%, breakable: false, inset: (x: 10pt, y: 8pt),
  fill: rgb("#f0f6f5"), stroke: (left: 1.6pt + accent),
)[
  #set par(justify: false, leading: 0.52em, spacing: 0.55em)
  #set text(size: 10pt)
  #text(fill: accent, weight: "bold")[\[Lean 4 / Modern Simplicity Note\]] #body
]

#let cite(..numbers) = box[
  \[#numbers.pos().map(n => link(label("ref-" + str(n)), str(n))).join([, ])\]
]

#let op(s) = math.op(math.sans(math.upright(s)))
#let (iden, comp, unit, injl, injr, case, pair, take, drop,
      assertl, assertr, fail, witness, sighash,
      bitSize, padl, padr, extraCellBnd, cellBnd, SHA256Block, tag) = (
  "iden", "comp", "unit", "injl", "injr", "case", "pair", "take", "drop",
  "assertl", "assertr", "fail", "witness", "sighash",
  "bitSize", "padl", "padr", "extraCellBnd", "cellBnd", "SHA256Block", "tag",
).map(op)
#let (sL, sR) = ($σ^𝐋$, $σ^𝐑$)
#let semM(x) = $⟦#x⟧_𝔐$
#let bm(x) = $⟪#x⟫^∗$
#let tcoff(x) = $⟪#x⟫^(op("tco"))_(op("off"))$
#let tcon(x) = $⟪#x⟫^(op("tco"))_(op("on"))$
#let ecbTco(x) = $extraCellBnd^(op("tco"))(#x)$
#let cur(c) = underline(offset: 0.18em, evade: false, stroke: 0.9pt, c)
#let frame(body) = text(font: "JuliaMono", size: 10pt, body)
#let infer(premises, conclusion) = grid(
  columns: 1, align: center,
  inset: (x: 3pt, y: 2pt),
  premises,
  grid.hline(stroke: 0.55pt),
  conclusion,
)

#align(center)[
  #text(22pt, weight: "bold")[#title]

  #text(13pt)[Russell O'Connor] \
  #link("mailto:roconnor@blockstream.com")[roconnor\@blockstream.com] · 2017-12-13

  #link("https://arxiv.org/abs/1711.03028")[arXiv:1711.03028] ·
  #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0] ·
  #link(repo + "/docs/paper/ATTRIBUTION.md")[Attribution and changes] ·
  #link(repo + "/docs/paper/README.md")[Theorem index]
]

#align(center)[
  #set text(size: 9.5pt)
  #link(<sec-1>)[Introduction] · #link(<sec-2>)[Core Simplicity] · #link(<sec-3>)[Bit Machine] ·
  #link(<sec-4>)[Blockchains] · #link(<sec-5>)[Results] · #link(<sec-6>)[Conclusion] ·
  #link(<sec-a>)[A] · #link(<sec-b>)[B] · #link(<sec-c>)[C] · #link(<references>)[References]
]

#heading(numbering: none)[Abstract]

Simplicity is a typed, combinator-based, functional language without loops and recursion, designed to be used for crypto-currencies and blockchain applications.
It aims to improve upon existing crypto-currency languages, such as Bitcoin Script and Ethereum's EVM, while avoiding some of the problems they face.

#note[
  This edition gives the denotational semantics of core Simplicity in Lean 4.

  #lean("lean/SimplicityCore/Spec/Term.lean", 50, "Term.evalCore")
]

Simplicity also includes operational semantics that are defined with an abstract machine that we call the Bit Machine.
The Bit Machine is used as a tool for measuring the computational space and time resources needed to evaluate Simplicity programs.
Owing to its Turing incompleteness, Simplicity is amenable to static analysis that can be used to derive upper bounds on the computational resources needed, prior to execution.
While Turing incomplete, Simplicity can express any finitary function, which we believe is enough to build useful “smart contracts” for blockchain applications.

= License <sec-0>

This work is licensed under a #link("https://creativecommons.org/licenses/by/4.0/")[Creative Commons Attribution 4.0 International License].

#note[
  This adaptation of Russell O'Connor's 2017 paper (arXiv:1711.03028) uses the Lean 4 development at revision 6c52e7b. The paper and editorial notes are licensed under CC BY 4.0. The repository code, including the excerpts in Appendix A, retains its MIT OR Apache-2.0 license. The original first-person voice, examples and projections describe 2017. Marked notes replace the original formalization references and identify modern differences. See #link(repo + "/docs/paper/ATTRIBUTION.md")[ATTRIBUTION.md] for the changes.
  Blue theorem headings open the corresponding Lean declarations. For @thm-2-3 the link covers compression only.
]

= Introduction <sec-1>

Blockchain and distributed ledger technologies define protocols that allow large, ad-hoc, groups of users to transfer value between themselves without needing to trust each other or any central authority.
Using public-key cryptography, users can sign transactions that transfer ownership of funds to other users.
To prevent transactions from conflicting with each other, for example when one user attempts to transfer the same funds to multiple different users at the same time, a consistent sequence of blocks of transactions is committed using a proof of work scheme.
This proof of work is created by participants called miners.
Each user verifies every block of transactions; among multiple sequences of valid blocks, the sequence with the most proof of work is declared to be authoritative.

Bitcoin~#cite(20) was the first protocol to use this blockchain technology to create a secure and permissionless crypto-currency.
It comes with a built-in programming language, called Bitcoin Script~#cite(6, 22), which determines if a transaction is authorized to transfer funds.
Rather than sending funds to a specific party, users send funds to a specific Bitcoin Script program.
This program guards the funds and only allows them to be redeemed by a transaction input that causes the program to return successfully.
Every peer in the Bitcoin network must execute each of these programs with the input provided by the transaction data and all these programs must return successfully in order for the given transaction to be considered valid.

A typical program specifies a public key and simply requires that a valid digital signature of the transaction for that key be provided.
Only someone with knowledge of the corresponding private key can create such a signature.

Funds can be guarded by more complex programs.
Examples range from simpler programs that require signatures from multiple parties, permitting escrow services~#cite(14), to more complex programs that allow for zero-knowledge contingent payments~#cite(19), allowing for trustless and atomic purchases of digital data.
This last example illustrates how Bitcoin Script can be used to build smart contracts, which allow parties to create conditional transactions that are enforced by the protocol itself.

Because of its Script language, Bitcoin is sometimes described as programmable money.

== Bitcoin Script <sec-1-1>

Bitcoin Script is a stack-based language similar to Forth.
A program in Bitcoin Script is a sequence of operations for its stack machine.
Bitcoin Script has conditionals but no loops, thus all programs halt and the language is not Turing complete.

Originally, these programs were committed as part of the output field of a Bitcoin transaction.
The program from the output being redeemed is executed starting with the initial stack provided by the input redeeming it.
The program is successful if it completes without crashing and leaves a non-zero value on the top of stack.

Later, a new option called _pay to script hash_ (P2SH)~#cite(1) was added to Bitcoin.
Using this option, programs are committed by specifying a hash of the source code as part of the output field of a Bitcoin transaction.
The input field of a redeeming Bitcoin transaction then provides both the program and the initial stack for the program.
The transaction is valid if the hash of the provided program matches the hash specified in the output being redeemed, and if that program executes successfully with the provided input, as before.
The main effect here is moving the cost of large programs from the person sending funds to the person redeeming funds.

Bitcoin Script has some drawbacks.
Many operations were disabled by Bitcoin's creator, Satoshi Nakamoto~#cite(21).
This has left Bitcoin Script with a few arithmetic (multiplication was disabled), conditional, stack manipulation, hashing, and digital-signature verification operations.
In practice, almost all programs found in Bitcoin follow a small set of simple templates to perform digital signature verification.

However, Bitcoin Script also has some desirable properties.
All Bitcoin Script operations are pure functions of the machine state except for the signature-verification operations.
These signature-verification operations require a hash of some of the transaction data.
Together, this means the program's success or failure is purely a function of the transaction data.
Therefore, the person creating a transaction can know whether the transaction they have created is valid or not.

Bitcoin Script is also amenable to static analysis, which is another desirable property.
The digital-signature verification operations are the most expensive operations.
Prior to execution, Bitcoin counts the number of occurrences of these operations to compute an upper bound on the number of expensive calls that may occur.
Programs whose count exceeds a certain threshold are invalid.
This is a form of static analysis that ensures the amount of computation that will be done isn't excessive.
Moreover, before committing a program to an output, the creator of the program can ensure that the amount of computation that will be done will not be excessive.

== Ethereum and the EVM <sec-1-2>

Ethereum~#cite(31) is another crypto-currency with programmable transactions.
It defines a language called EVM for its transactions.
While more expressive and flexible than Bitcoin Script, the design of Ethereum and the EVM has several issues.

The EVM is a Turing-complete programming language with a stack, random access memory, and persistent storage.
To prevent infinite loops, execution is limited by a counter called gas, which is paid for in Ethereum's unit of account, Ether, to the miner of the block containing the transaction.
Static analysis isn't practical with a Turing-complete language.
Therefore, when a program runs out of gas, the transaction is nullified but the gas is still paid to the miner to ensure they are compensated for their computation efforts.

Because of direct access to persistent storage, EVM programs are a function of both the transaction and the state of the blockchain at the point the transaction is inserted into the blockchain.
This means users cannot necessarily know what the result of their transaction will be when they create it, nor can they necessarily know how much gas will be consumed.
Users must provide enough gas to cover the worst-case use scenario and there is no general purpose algorithm that can compute that bound.
In particular, there is no practical general purpose way to tell if any given program will run out of gas in some context either at redemption time or creation time.
There have been some efforts to perform static analysis on a subset of the EVM language~#cite(5), but these tools are limited (e.g. they do not support programs with loops).

Unlike Bitcoin, there are many instances of ad-hoc, one-off, special purpose programs in Ethereum.
These programs are usually written in a language called Solidity~#cite(12) and compiled to the EVM.
These ad-hoc programs are regularly broken owing to the complex semantics of both Solidity and the EVM; the most famous of these failures were the DAO~#cite(8) and Parity's multiple signature validation program~#cite(26).

== A New Language <sec-1-3>

In this paper, we propose a new language that maintains or enhances the desirable properties that Bitcoin Script has while adding expressiveness.
Our design goals are:

- Create an expressive language that provides users with the tools needed to build novel programs and smart contracts.
- Enable static analysis that provides useful upper bounds on the amount of computation required.
- Minimize bandwidth and storage requirements and enhance privacy by removing unused code at redemption time.
- Maintain Bitcoin's design of self-contained transactions whereby programs do not have access to any information outside the transaction.
- Provide formal semantics that facilitate easy reasoning about programs using existing off-the-shelf proof-assistant software.

A few of these goals deserve additional explanation:

Static analysis allows the protocol to place limits on the amount of computation a transaction can have, so that nodes running the protocol are not overly burdened.
Furthermore, the static analysis can provide program creators with a general purpose tool for verifying that the programs they build will always fit within these limits.
Additionally, it is easy for the other participants in a contract to check the bounds on the smart contract's programs themselves.

Self-contained transactions ensure that execution does not depend on the global state of the blockchain.
Once a transaction's programs have been validated, that fact can be cached.
This is particularly useful when transactions are being passed around the network before inclusion in the blockchain;
once included in the blockchain, the programs do not need to be executed again.

Finally, formal semantics that work with proof-assistant software provide the opportunity for contract developers to reason about their programs to rule out logical errors and to help avoid scenarios like the DAO and Parity's multi-signature program failure.

Like Bitcoin Script and the EVM, our language is designed as low-level language for executing smart contracts, not as a language for coding in directly.
As such, we expect it to be a target for other, higher-level, languages to be compiled to.

We call our new language _Simplicity_.

#note[
  The proofs here concern Simplicity. The accounts of Bitcoin Script and the EVM above are historical background. The development gives a constructive account of expressiveness and bounds the space used by translated programs.

  #lean("lean/SimplicityCore/Spec/Term.lean", 158, "simplicity_completeness")~·
  #lean("lean/SimplicityCore/Spec/StaticAnalysis.lean", 643, "program_cellBound_correct")
]

= Core Simplicity <sec-2>

Simplicity is a typed combinator language.
Each well-typed Simplicity expression is associated with two types, an input type and an output type.
Every expression denotes a function from its input type to its output type.

== Types in Simplicity <sec-2-1>

#figure([
  #grid(
    columns: 2, align: center + bottom, column-gutter: 2em, row-gutter: 1em,
    infer([], $iden : A ⊢ A$),
    infer($s : A ⊢ B quad t : B ⊢ C$, $comp s thin t : A ⊢ C$),
    infer([], $unit : A ⊢ 𝟙$),
    infer($t : A ⊢ B$, $injl t : A ⊢ B + C$),
    infer($t : A ⊢ C$, $injr t : A ⊢ B + C$),
    infer($s : A × C ⊢ D quad t : B × C ⊢ D$, $case s thin t : (A + B) × C ⊢ D$),
    infer($s : A ⊢ B quad t : A ⊢ C$, $pair s thin t : A ⊢ B × C$),
    infer($t : A ⊢ C$, $take t : A × B ⊢ C$),
    grid.cell(colspan: 2, infer($t : B ⊢ C$, $drop t : A × B ⊢ C$)),
  )
], caption: [Typing rules for the terms of core Simplicity.]) <figure-1>

Types in Simplicity come in three flavors.

- The unit type, written as $𝟙$, is the type with one element.
- A sum type, written as $A + B$, contains the tagged union of values from either the left type $A$ or the right type $B$.
- A product type, written as $A × B$, contains pairs of elements with the first one from the type $A$ and the second one from the type $B$.

There are no recursive types in Simplicity.
Every type in Simplicity only contains a finite number of values;
the number of possible values a type contains can be computed by interpreting the type as an arithmetic expression.

#note[
  The three constructors give the type grammar. The cardinality recursion counts the inhabitants, and an explicit bijection identifies them with a finite interval.

  #lean("lean/SimplicityCore/Spec/Ty.lean",
    13, "Ty", 14, "Ty.unit", 15, "Ty.sum", 16, "Ty.prod", 23, "Ty.Sem",
  )~·
  #lean("lean/SimplicityCore/Spec/Paper/Examples.lean",
    10, "tyCard", 15, "tyCard_pos", 26, "tyCardEquiv",
  )
]

== Terms in Simplicity <sec-2-2>

The term language for Simplicity is based on Gentzen's sequent calculus~#cite(13).
We write a type-annotated Simplicity expression as $t : A ⊢ B$ where $t$ a Simplicity expression, $A$ is the expression's input type, and $B$ is the expression's output type.

The core of Simplicity consists of nine combinators for building expressions.
They capture the fundamental operations for the three flavors of types in Simplicity.
The typing rules for these nine combinators is given in @figure-1.

#note[
  @figure-1 corresponds to the first nine constructors of the indexed term type. Each constructor enforces its premises through its arguments. The core predicate excludes all seven extensions.

  #lean("lean/SimplicityCore/Spec/Term.lean",
    11, "Term", 42, "Term.IsCore", 13, "Term.iden", 14, "Term.comp", 15, "Term.unit",
    16, "Term.injl", 17, "Term.injr", 18, "Term.case", 20, "Term.pair", 21, "Term.take",
    22, "Term.drop",
  )
]

We can classify the combinators based on the flavor of types they support.

- The $unit$ term returns the singular value of the unit type and ignores its argument.
- The $injl$ and $injr$ combinators create tagged values, while the $case$ combinator, Simplicity's branching operation, evaluates one of its two sub-expressions based on the tag of the first component of its input.
- The $pair$ combinator creates pairs, while the $take$ and $drop$ combinators access first and second components of a pair respectively.
- The $iden$ and $comp$ combinators are not specific to any flavor of type. The $iden$ term represents the identity function for any type and the $comp$ combinator provides function composition.

Simplicity expressions form an abstract syntax tree.
The leaves of this tree are either $iden$ or $unit$ terms.
The nodes are one of the other seven combinators.
Each node has one or two children depending on which combinator the node represents.

Precise semantics are given in the next section.
Extensions to this core set of combinators is given in Section~#link(<sec-4>)[4].

== Denotational Semantics of Simplicity <sec-2-3>

Before giving the semantics of Simplicity terms, we need notations for the values of Simplicity types.

- We write $⟨⟩ : 𝟙$ for the singular value of the unit type.
- We write $sL (a) : A + B$ when $a : A$ for left-tagged values of the sum type.
- We write $sR (b) : A + B$ when $b : B$ for right-tagged values of the sum type.
- We write $⟨a,b⟩ : A × B$ when $a : A$ and $b : B$ for values of the pair type.

We emphasize that these values are not directly representable in Simplicity because Simplicity expressions can only denote functions;
we use these values only to define the functional semantics of Simplicity.

Simplicity's denotational semantics are recursively defined.
For an expression $t : A ⊢ B$, we define its semantics $⟦t⟧ : A → B$ as follows.

$
  ⟦iden⟧(a) &≔ a \
  ⟦comp s thin t⟧(a) &≔ ⟦t⟧(⟦s⟧(a)) \
  ⟦unit⟧(a) &≔ ⟨⟩ \
  ⟦injl t⟧(a) &≔ sL (⟦t⟧(a)) \
  ⟦injr t⟧(a) &≔ sR (⟦t⟧(a)) \
  ⟦case s thin t⟧⟨sL (a),c⟩ &≔ ⟦s⟧⟨a,c⟩ \
  ⟦case s thin t⟧⟨sR (b),c⟩ &≔ ⟦t⟧⟨b,c⟩ \
  ⟦pair s thin t⟧(a) &≔ ⟨⟦s⟧(a),⟦t⟧(a)⟩ \
  ⟦take t⟧⟨a,b⟩ &≔ ⟦t⟧(a) \
  ⟦drop t⟧⟨a,b⟩ &≔ ⟦t⟧(b)
$

#note[
  Appendix A reproduces the Lean 4 definitions using only Init. One recursive definition implements all ten equations, with separate patterns for the two tags of a case. The extended evaluator agrees on core inputs.

  #lean("lean/SimplicityCore/Spec/Ty.lean", 23, "Ty.Sem")~·
  #lean("lean/SimplicityCore/Spec/Term.lean", 50, "Term.evalCore")~·
  #lean("lean/SimplicityCore/Spec/Semantics.lean", 53, "eval_core_eq")
]

Having semantics in a general purpose proof assistant allows us to formally reason both about programs written in Simplicity and about algorithms that analyze Simplicity programs.

== Completeness <sec-2-4>

Simplicity cannot express general computation.
It can only express finitary functions, because each Simplicity type contains only finitely many values.
However, within this domain, Simplicity's set of combinators is complete:
any function between Simplicity's types can be expressed.

#theorem("2")[Finitary Completeness][
  Let $A$ and $B$ be Simplicity types.
  Let $f : A → B$ be any function between these types.
  Then there exists some core Simplicity expression $t : A ⊢ B$ such that $⟦t⟧ = f$.
] <thm-2-1>

#note[
  @thm-2-1 is constructive. The proof builds a term from a function and proves equality on every input.

  #lean("lean/SimplicityCore/Spec/Term.lean", 158, "simplicity_completeness") <lean-thm-2-1>~·
  #lean("lean/SimplicityCore/Spec/Term.lean",
    151, "reifyCore", 123, "reify", 130, "reify_isCore", 139, "reify_correct", 89, "reifyProd",
    97, "reifyProd_isCore", 108, "reifyProd_correct", 68, "scribe", 74, "scribe_isCore",
    80, "scribe_correct",
  )
]

This theorem holds because functions between finite types can be described, in principle, by a lookup table that maps inputs to outputs.
In principle, such a lookup table can be encoded as a Simplicity expression that does repeated case analysis on its input and returns a fixed-output value for each possible case.

However, using this theorem to construct Simplicity expressions is not practical.
For example, a lookup table for the compression function for SHA-256~#cite(24), which maps 768 bits to 256 bits, would be astronomical in size, requiring $2^776$ bits.
To create practical programs in Simplicity, we need to take advantage of structured computation in order to succinctly express functions.

== Example Programs <sec-2-5>

The combinators of core Simplicity may seem paltry, so in this section we illustrate how we can construct programs in Simplicity.
We begin by defining a type for a bit, $𝟚$, as the sum of two unit types.

$ 𝟚 ≔ 𝟙 + 𝟙 $

We choose an interpretation of bits as numbers where we define the left-tagged value as denoting zero and the right tagged value as denoting one.

$
  ⌈sL ⟨⟩⌉_𝟚 &≔ 0 \
  ⌈sR ⟨⟩⌉_𝟚 &≔ 1
$

We can write Simplicity programs to manipulate bits.
For example, we can define the $op("not")$ function to flip a bit.

$
  op("not") &: 𝟚 ⊢ 𝟚 \
  op("not") &≔ comp thin (pair iden unit) thin (case thin (injr unit) thin (injl unit))
$

#note[
  The two tags encode zero and one. The negation term implements precisely the displayed case split.

  #lean("lean/SimplicityCore/Spec/Ty.lean", 48, "Ty.two")~·
  #lean("lean/SimplicityCore/Spec/Paper/Adders.lean",
    22, "toBit", 12, "notTerm", 15, "notTerm_isCore", 18, "notTerm_correct",
  )
]

By recursively taking products, we can define types for multi-bit words.

$
  𝟚^1 &≔ 𝟚 \
  𝟚^(2n) &≔ 𝟚^n × 𝟚^n
$

For example, the $𝟚^32$ type can represent 32-bit words.

We recursively define the interpretation of pairs of words as numbers, choosing to use big-endian order.

$ ⌈⟨a,b⟩⌉_(𝟚^(2n)) ≔ ⌈a⌉_(𝟚^n) ⋅ 2^n + ⌈b⌉_(𝟚^n) $

#note[
  The Lean index is the logarithm of the width. A word at index k contains $2^k$ bits, with the high half first. The bijection supplies both interpretation and its inverse.

  #lean("lean/SimplicityCore/Spec/Ty.lean", 51, "Ty.word", 58, "Ty.word_bitSize", 64, "Ty.wordEquiv")~·
  #lean("lean/SimplicityCore/Spec/Paper/Examples.lean", 20, "tyCard_word")~·
  #lean("lean/SimplicityCore/Spec/Paper/Adders.lean", 62, "wordValue", 65, "wordValue_pair")
]

We can write a half-adder of two bits in Simplicity.

$
  op("half-adder") &: 𝟚 × 𝟚 ⊢ 𝟚^2 \
  op("half-adder") &≔ case thin (drop thin (pair thin (injl unit) thin iden)) \
  &quad (drop thin (pair iden op("not")))
$

We can prove the $op("half-adder")$ expression correct.

#theorem("2")[Half Adder Correct][
  Let $a, b : 𝟚$ be two bits.
  Then

  $ ⌈⟦op("half-adder")⟧⟨a,b⟩⌉_(𝟚^2) = ⌈a⌉_𝟚 + ⌈b⌉_𝟚 $
] <thm-2-2>

#note[
  @thm-2-2 reads the first output as carry and the second as sum. The proof checks the four input pairs.

  #lean("lean/SimplicityCore/Spec/Paper/Adders.lean", 24, "halfAdder", 27, "halfAdder_isCore")~·
  #lean("lean/SimplicityCore/Spec/Paper/Adders.lean", 31, "halfAdder_correct") <lean-thm-2-2>
]

This particular theorem can be proven by exhaustive case analysis (there are only four cases) and equational reasoning using Simplicity's denotational semantics.

We continue and define a full adder by combining two half adders.
From there we can build ripple-carry adders for larger word sizes by combining full adders from smaller word sizes.
The interested reader can find the Simplicity expressions for these full adders in Appendix~#link(<sec-b>)[B].

Continuing, we can build multipliers and other bit-manipulation functions.
These can be combined to implement more sophisticated functions.

We have written the SHA-256 block compression function in Simplicity.
Using 256-bit arithmetic, we have also constructed expressions for elliptic curve operations over the Secp256k1 curve~#cite(9) that Bitcoin uses, and
we have built a form of ECDSA signature validation~#cite(23) in Simplicity.

#note[
  The 2017 example uses ECDSA. The modern signature jets implement BIP-340 Schnorr. Acceptance implies the Schnorr equation, canonical ranges and even y-coordinates for the public key and nonce point.

  #lean("lean/SimplicityCore/Spec/Jets/Secp256k1Curve.lean",
    252, "Secp.bip0340Verify", 258, "Secp.checkSigVerify", 246, "Secp.signatureHash",
  )~·
  #lean("lean/SimplicityCore/Verification/Secp256k1Ecmult.lean",
    340, "SchnorrEquation", 347, "bip0340Verify_sound", 382, "checkSigVerify_sound",
  )
]

To gain an understanding of the size of Simplicity expressions, let us examine our implementation of the SHA-256 block compression function, $op("sha-256-block") : 𝟚^256 × 𝟚^512 ⊢ 𝟚^256$.
Our Simplicity expression consists of 3 274 442 combinators.
However, this counts the total number of nodes in the abstract syntax tree that makes up the expression.
Several sub-expressions of this expression are duplicated and can be shared.
Imagine taking the abstract syntax tree and sharing identical sub-expressions to create a directed acyclic graph (DAG) representing the same expression.
Counting this way, the same expression contains only 1 130 unique typed sub-expressions, which is the number of nodes that would occur in the DAG representing the expression.

Taking advantage of shared sub-expressions is critical because it makes the representation of typical expressions exponentially smaller in size.
We choose to leave sub-expression sharing implicit in Simplicity's term language.
This ensures that Simplicity's semantics are not affected by how sub-expressions are shared.
However, we do transmit and store Simplicity expressions in a DAG format.
This DAG representation of expressions is also important when we consider static analysis in Section~#link(<sec-3-3>)[3.3].

#note[
  @thm-2-3 below retains the 2017 statement. The repository verifies the compression algorithm and its implementations. It does not construct or evaluate the original unshared tree of 3,274,442 combinators.

  #lean("lean/SimplicityCore/Spec/Jets/Core.lean", 17, "CoreJet.sha256Block")~·
  #lean("lean/SimplicityCore/Spec/SHA256.lean", 70, "SHA256.compress")
]

#theorem("2")[SHA-256 Correct][
  Let $a : 𝟚^256$ and $b : 𝟚^512$.
  Let $op("sha-256-block") : 𝟚^256 × 𝟚^512 ⊢ 𝟚^256$ be our Simplicity implementation of the SHA-256 block compression function.
  Let $SHA256Block : 𝟚^256 × 𝟚^512 → 𝟚^256$ be the SHA-256 block compression function.
  Then

  $ ⟦op("sha-256-block")⟧⟨a,b⟩ = SHA256Block⟨a,b⟩ $
] <thm-2-3>

#note[
  For a sixteen-word block, the sliding window agrees with a fold of 64 rounds over the expanded schedule. Big-endian decoding connects the byte interface to that definition. Track A proves agreement for the Rust routine and the block jet. Track B proves the linked AArch64 routine correct in 3,586 machine steps under its entry conditions and verifies the jet wrapper. These results make no claim about OpenSSL.

  #lean("lean/SimplicityCore/Spec/SHA256.lean", 48, "SHA256.round", 84, "SHA256.expandSchedule")~·
  #lean("lean/SimplicityCore/Spec/SHA256.lean", 189, "SHA256.compress_eq_schedule_fold") <lean-thm-2-3>~·
  #lean("lean/SimplicityCore/Spec/SHA256.lean", 214, "SHA256.compressBytes")~·
  #lean("lean/SimplicityCore/Verification/Sha256.lean", 393, "compress_refines")~·
  #lean("lean/SimplicityCore/Verification/Jets.lean", 912, "jet_sha_256_block_refines")~·
  #lean("lean-bin/SimplicityBin/Sha256Compress.lean",
    482, "compress_machine_code_correct", 511, "compress_pre_satisfiable",
  )~·
  #lean("lean-bin/SimplicityBin/CoreJets.lean", 384, "r4s_jet_sha_256_block_correct")
]

= The Bit Machine <sec-3>

One of the design goals for Simplicity is to be able to compute a bound on the computation costs of evaluating a Simplicity program.
While the denotational semantics of Simplicity are adequate for determining the functional behavior of Simplicity programs, we need operational semantics to provide a measure of computational resources used.
To do this, we create an abstract machine, called the Bit Machine, tailored for evaluating Simplicity programs.

The Bit Machine is an abstract imperative  machine whose state consists of two non-empty stacks of data frames.
One stack holds read-only frames, and the other stack holds write-only frames.
A data frame consists of an array of cells and a cursor pointing either at one of the cells or pointing just beyond the end of the array.
Each cell contains one of three values: a zero bit, a one bit, or an undefined value.
The Bit Machine has a set of instructions that manipulate the two stacks and their data frames.

Notionally, we will write a frame like in the following example.

#align(center, frame[\[01#cur("0")?1?1\]])

This frame contains 7 cells.
The $mono("?")$ character denotes a cell with an undefined value.
The $mono("0")$ and $mono("1")$ characters denotes cells with the corresponding bit value.
The frame's cursor is pointing to the underscored cell.

When a frame's cursor is pointing past the end of the array, we will write an underscore after the array's cells like the following.

#align(center, frame[\[010?1?1#cur("]")])

@table-1 illustrates an example of a possible state of the Bit Machine.
This example contains a read-frame stack that has four data frames and a write-frame stack that has two data frames.
The top frame of the read-frame stack is called the _active read frame_, and the top frame of the write-frame stack is called the _active write frame_.

#figure(
  table(
    columns: (auto, auto), inset: (x: 12pt, y: 5pt),
    stroke: none, fill: (x, y) => if y == 0 { rgb("#e4efef") },
    table.header([*read frame stack*], [*write frame stack*]),
    frame[\[100#cur("1")1??110101000\]], frame[\[11??1101#cur("]")],
    frame[\[#cur("0")000\]], frame[\[111#cur("?")?\]],
    frame[\[#cur("]")], [],
    frame[\[#cur("1")0\]], [],
    table.hline(stroke: 0.5pt + accent),
  ),
  caption: [Example state for the Bit Machine],
) <table-1>

#note[
  Read frames separate the prefix from the unread cells. Write frames store the written prefix in reverse order and count the remaining empty cells. Each stack has an active frame even when its inactive list is empty.

  #lean("lean/SimplicityCore/Spec/BitMachine.lean",
    10, "Cell", 37, "ReadFrame", 14, "WriteFrame", 55, "RunState", 49, "setFrame",
    26, "newWriteFrame", 30, "fullWriteFrame", 44, "readSize", 21, "writeSize",
    69, "runStateCells", 76, "runStateFrames",
  )
]

The Bit Machine has ten instructions to manipulate its state, which we describe below.

- $bold("nop")$ (#lean("lean/SimplicityCore/Spec/BitMachine.lean", 184, "Program.nop", 297, "nop_correct")):  This instruction doesn't change the state of the machine.
- $bold("write")(b)$ (#lean("lean/SimplicityCore/Spec/BitMachine.lean", 185, "Program.write", 299, "write_correct")):
  This instruction writes bit value $b$ to the cell under the active write frame's cursor and advances the cursor by one cell.
  - The value $b$ must be either $mono("0")$ or $mono("1")$ or else the machine crashes.
  - The active write frame's cursor must not be beyond the end of the array or else the machine crashes.
  - The cell written to must have an undefined value before writing to it or else the machine crashes.
- $bold("copy")(n)$ (#lean("lean/SimplicityCore/Spec/BitMachine.lean", 187, "Program.copy", 312, "copy_correct")):
  This instruction copies $n$ cells from the active read frame, starting at its cursor, to the active write frame, starting at its cursor, and advances the active write frame's cursor by $n$ cells.
  - There must be at least $n$ cells between the active read frame's cursor and the end of its array or else the machine crashes.
  - There must be at least $n$ cells between the active write frame's cursor and the end of its array and they all must have an undefined value before writing to them or else the machine crashes.
  - Note that undefined values can be copied.
- $bold("skip")(n)$ (#lean("lean/SimplicityCore/Spec/BitMachine.lean", 186, "Program.skip", 306, "skip_correct")):
  This instruction advances the active write frame's cursor by $n$ cells.
  - This instruction is allowed to advance the cursor to the point just past the end of the array; however if $n$ is large enough that it would advance it past this point, the machine crashes instead.
- $bold("fwd")(n)$ (#lean("lean/SimplicityCore/Spec/BitMachine.lean", 188, "Program.fwd", 318, "fwd_correct")):
  This instruction moves the active read frame's cursor forward by $n$ cells.
  - This instruction is allowed to advance the cursor to the point just past the end of the array; however if $n$ is large enough that it would advance it past this point, the machine crashes instead.
- $bold("bwd")(n)$ (#lean("lean/SimplicityCore/Spec/BitMachine.lean", 189, "Program.bwd", 324, "bwd_correct")):
  This instruction moves the active read frame's cursor backwards by $n$ cells.
  - If this instruction would move the cursor before the beginning of the array, the machine crashes instead.
- $bold("newFrame")(n)$ (#lean("lean/SimplicityCore/Spec/BitMachine.lean", 190, "Program.newFrame", 338, "newFrame_correct")):
  This instruction allocates a new frame with $n$ cells and pushes it onto the write-frame stack, making it the new active write frame.
  - The cursor for this new frame starts at the beginning of the array.
  - The cells of the new frame are initialized with undefined values.
- $bold("moveFrame")$ (#lean("lean/SimplicityCore/Spec/BitMachine.lean", 191, "Program.moveFrame", 343, "moveFrame_correct")):
  This instruction pops a frame off the write-frame stack and pushes it onto the read-frame stack.
  - The moved frame has its cursor reinitialized to the beginning of the array.
  - If this would leave the machine with an empty write frame stack, the machine crashes instead.
- $bold("dropFrame")$ (#lean("lean/SimplicityCore/Spec/BitMachine.lean", 192, "Program.dropFrame", 349, "dropFrame_correct")):
  This instruction pops a frame off the read-frame stack and deallocates it.
  - If this would leave the machine with an empty read-frame stack, the machine crashes instead.
- $bold("read")$ (#lean("lean/SimplicityCore/Spec/BitMachine.lean", 197, "Program.branch", 393, "branch_false_correct", 398, "branch_true_correct")):
  This instruction doesn't modify the state of the machine.
  Instead it returns the value of the bit under the active read frame's cursor to the machine's operator.
  - if the value under the active read frame's cursor is undefined, or if it is past the end of its array, the machine crashes instead.

The Bit Machine is deliberately designed to crash at anything resembling undefined behavior.

#note[
  The interpreter distinguishes running, aborting and crashing. The read instruction is expressed as a branch on the current cell. The two branch lemmas cover its defined values.

  #lean("lean/SimplicityCore/Spec/BitMachine.lean", 183, "Program", 168, "Outcome", 206, "exec")
]

== Bit Machine Values <sec-3-1>

We can use the Bit Machine to evaluate Simplicity programs on their inputs.
First, we define how many cells are needed to hold the values of a given type.

$
  bitSize(𝟙) &≔ 0 \
  bitSize(A + B) &≔ 1 + max(bitSize(A), bitSize(B)) \
  bitSize(A × B) &≔ bitSize(A) + bitSize(B)
$

The unit type doesn't need any bits to represent its one value.
A value of sum type needs one bit for its tag and then enough bits to represent either of its left or right values.
A value of product type needs space to hold both its values.

#note[
  One recursive function implements the three width equations. The two padding identities show that both sum branches occupy exactly that width.

  #lean("lean/SimplicityCore/Spec/Ty.lean",
    30, "Ty.bitSize", 36, "Ty.padL", 39, "Ty.padR", 41, "Ty.padL_bitSize", 44, "Ty.padR_bitSize",
  )
]

We precisely define a representation of values for Simplicity types as array of cells below:

$
  ⌜⟨⟩⌝_𝟙 &≔ mono("[]") \
  ⌜sL (a)⌝_(A + B) &≔ mono("[0]")⋅mono("[?]")^(padl(A,B))⋅⌜a⌝_A \
  ⌜sR (b)⌝_(A + B) &≔ mono("[1]")⋅mono("[?]")^(padr(A,B))⋅⌜b⌝_B \
  ⌜⟨a,b⟩⌝_(A × B) &≔ ⌜a⌝_A⋅⌜b⌝_B
$

For the notation above, $⋅$ denotes the concatenation of arrays of cells and $mono("[")b mono("]")^n$ denotes an array of $n$ cells all containing $b$.

The padding for left and right values fills the array with sufficient undefined values so that
the array ends up with the required length.

$
  padl(A,B) &≔ max(bitSize(A),bitSize(B)) - bitSize(A) \
  padr(A,B) &≔ max(bitSize(A),bitSize(B)) - bitSize(B)
$

Below are some examples of values represented as arrays of cells for the Bit Machine.
We define the inverse of $⌈⋅⌉_(𝟚^n)$ to be $⌊⋅⌋_(𝟚^n)$ that maps numbers to the values that represent them.

$
  ⌜sL (⌊3⌋_(𝟚^2))⌝_(𝟚^2 + 𝟚) &= mono("[011]") \
  ⌜sR (⌊0⌋_(𝟚))⌝_(𝟚^2 + 𝟚) &= mono("[1?0]")
$

The array of cells contains a list of the tags from the sum types and that is about it.
Notice that values of a multi-bit word type, $𝟚^n$, have exactly $n$ cells and the representation is identical to its big-endian binary representation.

#note[
  Encoding implements all four value clauses. Decoding recovers the input, including when another value follows it. The word lemmas relate cells to the compact big-endian representation.

  #lean("lean/SimplicityCore/Spec/Translate.lean",
    19, "encode", 25, "encode_length", 41, "decodePrefix", 69, "decodePrefix_encode_append",
    59, "decode", 82, "decode_encode", 134, "encode_word_eq_compactBits",
    143, "encode_wordEquiv_bit",
  )
]

== Operational Semantics <sec-3-2>

The operational semantics for Simplicity are given by recursively translating a Simplicity expression into a sequence of instructions for the Bit Machine.
@figure-2 defines $bm(t : A ⊢ B)$, which results in a sequence of instructions for the Bit Machine that evaluates the function $⟦t⟧$.

#figure([
  #set text(size: 9.5pt)
  $
    bm(iden : A ⊢ A) &≔ bold("copy")(bitSize(A)) \
    bm(comp s thin t : A ⊢ C) &≔ bold("newFrame")(bitSize(B)); bm(s : A ⊢ B); \
    &quad bold("moveFrame"); bm(t : B ⊢ C); \
    &quad bold("dropFrame") \
    bm(unit : A ⊢ 𝟙) &≔ bold("nop") \
    bm(injl t : A ⊢ B + C) &≔ bold("write")(mono("0")); bold("skip")(padl(B,C)); bm(t : A ⊢ B) \
    bm(injr t : A ⊢ B + C) &≔ bold("write")(mono("1")); bold("skip")(padr(B,C)); bm(t : A ⊢ C) \
    bm(case s thin t : (A + B) × C ⊢ D) &≔ "match "bold("read")" with" \
    &quad mono("0") → bold("fwd")(1 + padl(A,B)); \
    &quad quad bm(s : A × C ⊢ D); \
    &quad quad bold("bwd")(1 + padl(A,B)) \
    &quad mono("1") → bold("fwd")(1 + padr(A,B)); \
    &quad quad bm(t : B × C ⊢ D); \
    &quad quad bold("bwd")(1 + padr(A,B)) \
    bm(pair s thin t : A ⊢ B × C) &≔ bm(s : A ⊢ B); bm(t : A ⊢ C) \
    bm(take t : A × B ⊢ C) &≔ bm(t : A ⊢ C) \
    bm(drop t : A × B ⊢ C) &≔ bold("fwd")(bitSize(A)); bm(t : B ⊢ C); \
    &quad bold("bwd")(bitSize(A))
  $
], caption: [Operational Semantics for Simplicity using the Bit Machine.]) <figure-2>

#note[
  @figure-2 gives the nine core clauses of the translation. A temporary cursor shift brackets execution with forward and backward movement. @thm-3-1 follows by specializing the core result to the empty context.

  #lean("lean/SimplicityCore/Spec/Translate.lean", 195, "translate")~·
  #lean("lean/SimplicityCore/Spec/BitMachine.lean",
    202, "bump", 403, "bump_correct", 196, "Program.seq", 378, "seq_correct", 111, "Context",
    127, "fillContext", 114, "emptyCtx",
  )~·
  #lean("lean/SimplicityCore/Spec/Translate.lean", 252, "localBegin", 256, "localEnd")~·
  #lean("lean/SimplicityCore/Spec/Translate.lean", 550, "translate_core_correct") <lean-thm-3-1>~·
  #lean("lean/SimplicityCore/Spec/Translate.lean", 543, "translate_never_crashes")
]

#theorem("3")[Correctness of Operational Semantics][
  Let $t : A ⊢ B$ be any Simplicity expression.
  Let $v : A$ be any value of type $A$.
  Initialize a Bit Machine with

  - the value $⌜v⌝_A$ as the only frame on the read-frame stack with its cursor at the beginning of the frame, and
  - the value $mono("[?]")^(bitSize(B))$ as the only frame on the write-frame stack with its cursor at the beginning of the frame.

  After executing the instructions $bm(t : A ⊢ B)$, the final state of the Bit Machine has

  - the value $⌜v⌝_A$ as the only frame on the read-frame stack, with its cursor at the beginning of the frame, and
  - the value $⌜⟦t⟧(v)⌝_B$ as the only frame on the write-frame stack, with its cursor at the end of the frame.

  In particular, the Bit Machine never crashes during this execution.
] <thm-3-1>

The fact that the Bit Machine never crashes means that during execution it never reads from an undefined cell, nor does it ever write to a defined cell.
This means that, if one implements the Bit Machine on a real computer, one can use an ordinary array of bits to represent the array of cells and cells that are supposed to hold undefined values can be safely set to any bit value.
As long as this implementation only executes instructions translated from Simplicity and started from a proper initial state, the resulting computation will be the same as if one had used an explicit representation for undefined values.

== Static Analysis <sec-3-3>

Using the Bit Machine, we can measure computational resources needed by a Simplicity program.
For instance we can:

- count the number of instructions executed by the Bit Machine.
- count the number of cells copied by the Bit Machine.
- count the maximum number of cells in both stacks at any point during execution.
- count the maximum number of frames in both stacks at any point during execution.

The first two are measurements of time used by the Bit Machine, and the last two are measurements of space used by the Bit Machine.

Using simple static analysis, we can quickly compute an upper bound on these sorts of resource costs.
In this paper, we will focus on the example of counting the maximum number of cells in both stacks at any point during execution.
@figure-3 defines a function $cellBnd$ that computes an upper bound on the maximum number of cells that are needed during execution.

#figure([
  #set text(size: 9.5pt)
  $
    extraCellBnd(iden : A ⊢ A) &≔ thin 0 \
    extraCellBnd(comp s thin t : A ⊢ C) &≔ bitSize(B) + \
    &quad max(extraCellBnd(s : A ⊢ B), \
    &quad quad extraCellBnd(t : B ⊢ C)) \
    extraCellBnd(unit : A ⊢ 𝟙) &≔ thin 0 \
    extraCellBnd(injl t : A ⊢ B + C) &≔ extraCellBnd(t : A ⊢ B) \
    extraCellBnd(injr t : A ⊢ B + C) &≔ extraCellBnd(t : A ⊢ C) \
    extraCellBnd(case s thin t : (A + B) × C ⊢ D) &≔ max(extraCellBnd(s : A × C ⊢ D), \
    &quad quad extraCellBnd(t : B × C ⊢ D)) \
    extraCellBnd(pair s thin t : A ⊢ B × C) &≔ max(extraCellBnd(s : A ⊢ B), \
    &quad quad extraCellBnd(t : A ⊢ C)) \
    extraCellBnd(take t : A × B ⊢ C) &≔ extraCellBnd(t : A ⊢ C) \
    extraCellBnd(drop t : A × B ⊢ C) &≔ extraCellBnd(t : B ⊢ C)
  $

  $ cellBnd(t : A ⊢ B) ≔ bitSize(A) + bitSize(B) + extraCellBnd(t : A ⊢ B) $
], caption: [Definition of $cellBnd$.]) <figure-3>

#note[
  @figure-3 counts temporary cells and then adds the input and output widths. The bound ranges over every visited state, including intermediate states of sequences and branches.

  #lean("lean/SimplicityCore/Spec/StaticAnalysis.lean", 188, "extraCells", 270, "totalCells")~·
  #lean("lean/SimplicityCore/Spec/BitMachine.lean",
    419, "Visited", 464, "visited_seq", 481, "visited_branch",
  )~·
  #lean("lean/SimplicityCore/Spec/StaticAnalysis.lean", 527, "cellBound_correct")
]

#theorem("3")[Static Analysis of Cell Usage][
  Let $t : A ⊢ B$ be any Simplicity expression.
  Let $v : A$ be any value of type $A$.
  Initialize a Bit Machine as specified in @thm-3-1.
  The maximum number of cells in both stacks of the Bit Machine at any point during the execution of $bm(t : A ⊢ B)$ from this initial state never exceeds $cellBnd(t : A ⊢ B)$.
] <thm-3-2>

#note[
  @thm-3-2 uses the initial pair of frames from @thm-3-1. Separate results bound frame count and execution cost under the specified cost model.

  #lean("lean/SimplicityCore/Spec/StaticAnalysis.lean", 643, "program_cellBound_correct") <lean-thm-3-2>~·
  #lean("lean/SimplicityCore/Spec/StaticAnalysis.lean",
    210, "extraFrames", 274, "totalFrames", 651, "program_frameBound_correct", 226, "costBound",
    544, "execCost", 582, "costBound_correct",
  )
]

These kinds of static analyses are simple recursive functions of Simplicity expressions, and the intermediate results for sub-expressions can be shared.
By using a DAG for the in-memory representation of Simplicity expressions, we can transparently cache these intermediate results.
This means the time needed to compute static analysis is proportional to the size of the DAG representing the Simplicity expression, as opposed to the time needed for dynamic analysis such as evaluation, which may take time proportional to the size of the tree representing the Simplicity expression.

The Bit Machine is an abstract machine, so we can think of these sorts of static analyses as bounding abstract resource costs.
As long as the abstract resource costs are limited, then the resource costs of any implementation of Simplicity will also be limited.
These sorts of precise static analyses of resource costs are more sophisticated than what is currently available for Bitcoin Script.

Notice that the definition of $cellBnd$ does not directly reference the Bit Machine, so
limits on the bounds computed by these static analyses can be imposed on protocols that use Simplicity without necessarily requiring that applications use the Bit Machine for evaluation.
While we do use an implementation of the Bit Machine in our prototype Simplicity evaluator written in C, others are free to explore other models of evaluation.
For example, the Bit Machine copies data to implement the $iden$ combinator, but another model of evaluation might create shared references to data instead.

=== Tail Composition Optimization <sec-3-3-1>

Tail call optimization is an optimization used in many languages where a procedure's stack frame is freed prior to a call to another procedure when that call is the last command of the procedure.
The $comp$ combinator in Simplicity behaves much like a procedure call, and we can implement an analogous optimization for the translation of Simplicity to the Bit Machine.
Interested readers can find this tail composition optimized translation, $tcoff(t : A ⊢ B)$, defined in Appendix~#link(<sec-c>)[C], along with a static analysis of its memory use.

#note[
  Appendix C proves the optimized translation and its space bound separately.

  #lean("lean/SimplicityCore/Spec/Paper/TailComposition.lean", 40, "translateOff", 42, "translateOn")~·
  #lean("lean/SimplicityCore/Spec/Paper/TailBounds.lean", 15, "tcoExtra", 32, "tcoTotalCells")
]

== Jets <sec-3-4>

Evaluation of a Simplicity expression with the Bit Machine recursively traverses the expression.
Before evaluating some sub-expression $t : A ⊢ B$, the Bit Machine is always in a state where the active read frame is of the form

$ r_1 ⋅ ⌜v⌝_A ⋅ r_2 $

for some value $v : A$ and some arrays $r_1$ and $r_2$, and where the cursor is placed at the beginning of the $⌜v⌝_A$ array slice.

Furthermore the active write frame is of the form

$ w_1 ⋅ mono("[?]")^(bitSize(B)) ⋅ w_2 $

for some arrays $w_1$ and $w_2$, and where the cursor is placed at the beginning of the $mono("[?]")^(bitSize(B))$ array slice.

After the evaluation of the sub-expression $t : A ⊢ B$, the active write frame is of the form

$ w_1 ⋅ ⌜⟦t⟧(v)⌝_B ⋅ w_2 $

and where the cursor is placed at the beginning of the $w_2$ array slice.

Taking an idea found in Urbit~#cite(32), we notice that if we recognize a familiar sub-expression $t : A ⊢ B$, the interpreter may bypass the BitMachine's execution of $bm(t : A ⊢ B)$ and instead directly compute and write $⌜⟦t⟧(v)⌝_B$ to the active write frame.
Following Urbit, we call such a familiar expression and the code that replaces it a _jet_.

#note[
  The local-state theorem quantifies over the surrounding frames and cursors. A jet call can return a result or abort.

  #lean("lean/SimplicityCore/Spec/BitMachine.lean", 121, "LocalState")~·
  #lean("lean/SimplicityCore/Spec/Translate.lean", 489, "translate_correct")~·
  #lean("lean/SimplicityCore/Spec/BitMachine.lean",
    195, "Program.callJet", 177, "JetResult", 362, "callJet_correct", 371, "callJet_aborted",
  )
]

Jets are essential for making Simplicity a practical language.
For our Blockchain application we expect to have jets for at least the following expressions:

- arithmetic operations (addition, subtraction, and multiplication) from 8-bit to 256-bit word size,
- comparison operations (less than, less than or equal to, equality) from 8-bit to 256-bit word size,
- logical bitwise operation for 8-bit to 256-bit word sizes,
- constant functions for every possible 8-bit word,
- compression functions from hash functions such as SHA-256's compression function,
- elliptic curve point operations for the Secp256k1 curve~#cite(9), and
- digital signature validation for ECDSA~#cite(23) or Schnorr~#cite(28) signatures.

#note[
  The Core catalog has 368 jets. Bitcoin has 428 and Elements has 471, each including Core. Execution proofs compare implementations with their specified jet semantics. A specification need not include an expanded combinator tree for every jet.

  #lean("lean/SimplicityCore/Spec/Term.lean", 34, "Term.jet")~·
  #lean("lean/SimplicityCore/Spec/Jets/Core.lean",
    40, "CoreJet.count", 537, "CoreJet.catalog_length",
  )~·
  #lean("lean/SimplicityCore/Spec/Jets/Bitcoin.lean", 175, "BitcoinJet.count")~·
  #lean("lean/SimplicityCore/Spec/Jets/Elements.lean", 121, "ElementsJet.count")~·
  #lean("lean/SimplicityCore/Spec/Jets/Core.lean", 589, "CoreJet.eval")~·
  #lean("lean/SimplicityCore/Spec/Jets/Bitcoin.lean", 298, "BitcoinJet.eval")~·
  #lean("lean/SimplicityCore/Spec/Jets/Elements.lean", 660, "ElementsJet.eval")~·
  #lean("lean/SimplicityCore/Verification/Jets.lean", 982, "exec_core_jet_refines")~·
  #lean("lean/SimplicityCore/Verification/BitcoinExecution.lean", 533, "exec_into_bitcoin_refines_eval")~·
  #lean("lean/SimplicityCore/Verification/ElementsExecution.lean", 277, "exec_into_elements_refines_eval")
]

We take advantage of the fact that the representation of the values used for arithmetic expressions in the Bit Machine match the binary memory format for real hardware.
This lets us write these jets by directly reading from and writing to data frames.

#note[
  The modern SHA-256 CTX8 type occupies 830 bits. The buffer holds up to 63 bytes with six presence bits, followed by a 64-bit counter and a 256-bit state. This corrects the 838-bit comment in upstream frame.c.

  #lean("lean/SimplicityCore/Spec/Jets/Ctx8.lean",
    16, "bufferTy", 20, "buffer63Ty", 22, "ctx8Ty", 24, "ctx8Ty_bitSize",
  )
]

Jets have several nice properties:

- Jets provide a formal specification of their behavior.
  The implementation of a jet must produce output identical to the output that would be produced by the Simplicity expression being replaced.
  There is no possibility for an ambiguous interpretation of what a jet computes.
- Jets cannot accidentally introduce new behavior or new side effects because they can only replicate the behavior of Simplicity expressions.
  To add new behavior to Simplicity we must explicitly extend Simplicity (see Section~#link(<sec-4>)[4]).
- Jets are transparent when it comes to reasoning about Simplicity expressions.
  Jets are logically equal to the code they replace.
  Therefore, when proving properties of one's Simplicity code, jets can safely be ignored.

Naturally, we expect jetted expressions to have properties already proven and available; this will aid reasoning about Simplicity programs that make use of jets.

Because jets are transparent, the static analyses of resource costs are not affected by their existence.
To encourage the use of jets, we anticipate discounts to be applied to the resource costs of programs that use jets based on the estimated savings of using jets.

When a suitably rich set of jets is available, we expect the bulk of the computation specified by a Simplicity program to be made up of these jets, with only a few combinators used to combine the various jets.
This should bring the computational requirements needed for Simplicity programs in line with existing blockchain languages.
In light of this, one could consider Simplicity to be a family of languages, where each language is defined by a set of jets that provide computational elements tailored for its particular application.

= Integration with Blockchains <sec-4>

Core Simplicity is language that does pure computation.
In order to interact with blockchains we extend Simplicity with new combinators.

== Transaction Digests <sec-4-1>

The main operation used in Bitcoin Script is `OP_CHECKSIG` which, given a public key, a digital signature, and a SigHash type~#cite(15),
generates a digest of the transaction in accordance with the SigHash type and validates that the digital signature for the digest is correct for the given public key.
This operation allows users to create programs that require their signatures for their transactions to be authorized.

In core Simplicity we can implement, and jet, the digital signature validation algorithm.
However, it is not possible to generate the transaction digest because core Simplicity doesn't have access to the transaction data.
To remedy this, we add a new primitive combinator to Simplicity

#align(center, infer([], $sighash : op("SigHashType") ⊢ 𝟚^256$))

where $op("SigHashType") ≔ (𝟙 + 𝟚) × 𝟚$ is a Simplicity type suitable for encoding all possible SigHash types.

This combinator returns the digest of the transaction for the given SigHash type.
Together with the Simplicity implementation of digital signature verification, we can implement the equivalent of Bitcoin's `OP_CHECKSIG`.

#note[
  The proposed SigHashType input belongs to the 2017 example. The modern Bitcoin and Elements sigAllHash jets take unit and read the digest from their respective transaction environments.

  #lean("lean/SimplicityCore/Spec/Jets/Bitcoin.lean",
    112, "BitcoinJet.sigAllHash", 65, "Bitcoin.sigAllHash", 380, "BitcoinJet.jetSem",
  )~·
  #lean("lean/SimplicityCore/Spec/Jets/Elements.lean", 12, "ElementsJet.sigAllHash")~·
  #lean("lean/SimplicityCore/Spec/Jets/ElementsTx.lean", 328, "Elements.sigAllHash")~·
  #lean("lean/SimplicityCore/Spec/Jets/Elements.lean", 841, "ElementsJet.jetSem")~·
  #lean("lean/SimplicityCore/Spec/Paper/Examples.lean", 148, "sigHashRoot")
]

We can add other primitives to Simplicity to access specific fields of transaction data in order to implement features such as Bitcoin's timelock operations~#cite(30, 7).
While Simplicity avoids providing direct access to persistent storage, one could imagine an application where transactions contain data for transactional updates to a persistent store.
Simplicity could support primitives to read the details of these transactional updates and thereby enforce any set of programmable rules on them.

== Merklized Abstract Syntax Tree <sec-4-2>

Recall that when using P2SH, users commit to their program by hashing it and placing that hash in the outputs of transactions.
Only when redeeming their funds does the user reveal their program, whose hash must match the committed hash.

_Pay to Merklized Abstract Syntax Tree_, or _P2MAST_~#cite(17), enhances the P2SH idea.
Instead of hashing a linear encoding of a Simplicity expression, we use the SHA-256's block compression function, $SHA256Block : 𝟚^256 × 𝟚^512 → 𝟚^256$, to recursively hash Simplicity sub-expressions.
This computes a Merkle root of Simplicity's abstract syntax tree that we denote by $\#(⋅)$ and define as

$
  \#(iden) &≔ SHA256Block⟨tag_(iden),⌊0⌋_(𝟚^512)⟩ \
  \#(comp s thin t) &≔ SHA256Block⟨tag_(comp),⟨\#(s),\#(t)⟩⟩ \
  \#(unit) &≔ SHA256Block⟨tag_(unit),⌊0⌋_(𝟚^512)⟩ \
  \#(injl t) &≔ SHA256Block⟨tag_(injl),⟨\#(t),⌊0⌋_(𝟚^256)⟩⟩ \
  \#(injr t) &≔ SHA256Block⟨tag_(injr),⟨\#(t),⌊0⌋_(𝟚^256)⟩⟩ \
  \#(case s thin t) &≔ SHA256Block⟨tag_(case),⟨\#(s),\#(t)⟩⟩ \
  \#(pair s thin t) &≔ SHA256Block⟨tag_(pair),⟨\#(s),\#(t)⟩⟩ \
  \#(take t) &≔ SHA256Block⟨tag_(take),⟨\#(t),⌊0⌋_(𝟚^256)⟩⟩ \
  \#(drop t) &≔ SHA256Block⟨tag_(drop),⟨\#(t),⌊0⌋_(𝟚^256)⟩⟩ \
  \#(sighash) &≔ SHA256Block⟨tag_(sighash),⌊0⌋_(𝟚^512)⟩
$

where $tag_c : 𝟚^256$ is an appropriate unique set of initial vectors per combinator.
We use the SHA-256 hash of the combinator name for its $tag$ value.

#note[
  The equations above are historical. Modern unary commitments use 0 || child, reversing the 2017 child || 0 block. The zero half is 256 bits. Identity, unit and witness use their tagged midstates directly. The two-child case keeps left before right.

  #lean("lean/SimplicityCore/Spec/SHA256.lean",
    229, "SHA256.compressHalf", 218, "SHA256.compress2x32",
  )~·
  #lean("lean/SimplicityCore/Verification/Sha256.lean", 562, "compress_half_refines")~·
  #lean("lean-bin/SimplicityBin/CompressInto.lean", 294, "compress_half_into_correct")~·
  #lean("lean/SimplicityCore/Spec/MerkleRoot.lean",
    244, "Merkle.cmrIden", 249, "Merkle.cmrComp", 243, "Merkle.cmrUnit", 245, "Merkle.cmrInjl",
    246, "Merkle.cmrInjr", 250, "Merkle.cmrCase", 251, "Merkle.cmrPair", 247, "Merkle.cmrTake",
    248, "Merkle.cmrDrop", 253, "Merkle.cmrWitness", 255, "Merkle.cmrJet",
  )
]

#note[
  The modern IV is the BIP-340 tagged midstate obtained by compressing two copies of the tag digest from the SHA-256 initial state. Each of the 34 precomputed IVs has a checked equality.

  *Tag derivation* ·
  #lean("lean/SimplicityCore/Spec/SHA256.lean", 312, "SHA256.tagBytes")~·
  #lean("lean/SimplicityCore/Verification/Sha256.lean", 795, "bip340_tag_refines")

  *Type* ·
  #lean("lean/SimplicityCore/Spec/MerkleRoot.lean",
    163, "Merkle.tmrUnitIv_eq_tag", 165, "Merkle.tmrSumIv_eq_tag", 167, "Merkle.tmrProdIv_eq_tag",
  )

  *Commitment* ·
  #lean("lean/SimplicityCore/Spec/MerkleRoot.lean",
    170, "Merkle.cmrUnitIv_eq_tag", 172, "Merkle.cmrIdenIv_eq_tag", 174, "Merkle.cmrInjlIv_eq_tag",
    176, "Merkle.cmrInjrIv_eq_tag", 178, "Merkle.cmrTakeIv_eq_tag", 180, "Merkle.cmrDropIv_eq_tag",
    182, "Merkle.cmrCompIv_eq_tag", 184, "Merkle.cmrCaseIv_eq_tag", 186, "Merkle.cmrPairIv_eq_tag",
    188, "Merkle.cmrDisconnectIv_eq_tag", 190, "Merkle.cmrWitnessIv_eq_tag",
    192, "Merkle.cmrFailIv_eq_tag", 194, "Merkle.cmrJetIv_eq_tag",
  )

  *Identity* ·
  #lean("lean/SimplicityCore/Spec/MerkleRoot.lean",
    197, "Merkle.hiddenIv_eq_tag", 199, "Merkle.identityIv_eq_tag",
    201, "Merkle.imrDisconnectIv_eq_tag", 203, "Merkle.imrWitnessIv_eq_tag",
  )

  *Annotated* ·
  #lean("lean/SimplicityCore/Spec/MerkleRoot.lean",
    206, "Merkle.amrUnitIv_eq_tag", 208, "Merkle.amrIdenIv_eq_tag", 210, "Merkle.amrInjlIv_eq_tag",
    212, "Merkle.amrInjrIv_eq_tag", 214, "Merkle.amrTakeIv_eq_tag", 216, "Merkle.amrDropIv_eq_tag",
    218, "Merkle.amrCompIv_eq_tag", 220, "Merkle.amrCaseIv_eq_tag",
    222, "Merkle.amrAssertlIv_eq_tag", 224, "Merkle.amrAssertrIv_eq_tag",
    226, "Merkle.amrPairIv_eq_tag", 228, "Merkle.amrDisconnectIv_eq_tag",
    230, "Merkle.amrWitnessIv_eq_tag", 232, "Merkle.amrFailIv_eq_tag",
  )
]

When computing Merkle roots, like other kinds of static analysis, the intermediate results of sub-expressions can be shared.
Bitcoin Script cannot share sub-expressions in this manner due to the linear encoding of Bitcoin Script programs.

#note[
  The type root (TMR), commitment root (CMR), identity root before finalization (IMR), final identity hash (IHR) and annotated root (AMR) serve different purposes. Finalization binds source and target type roots. For core terms IMR equals CMR. The wire check characterizes maximal sharing by distinct live identity hashes and domain-separated hidden commitments.

  #lean("lean/SimplicityCore/Spec/MerkleRoot.lean",
    296, "Merkle.typeRoot", 421, "Merkle.cmr", 440, "Merkle.imr", 459, "Merkle.ihr",
    263, "Merkle.ihrFinalize", 463, "Merkle.amr", 519, "Merkle.imr_eq_cmr_of_isCore",
    262, "Merkle.hiddenIdentityHash",
  )~·
  #lean("lean/SimplicityCore/Verification/WireSharing.lean", 433, "verify_wire_sharing_into_iff")
]

Another advantage of Merkle roots is that unused branches of $case$ expressions can be pruned at redemption time.
Each unused branch can be replaced with the value of its Merkle root.
This saves on bandwidth, storage costs, and enhances privacy by not revealing more of a Simplicity program than necessary.
Again, this is something not possible in Bitcoin Script.

To enable redemption of pruned Simplicity expressions, we add two new combinators to replace the $case$ combinator when pruning.

#align(center, infer($s : A × C ⊢ D quad h : 𝟚^256$, $assertl s thin h : (A + B) × C ⊢ D$))

#align(center, infer($h : 𝟚^256 quad t : B × C ⊢ D$, $assertr h thin t : (A + B) × C ⊢ D$))

These assertion combinators follow the same form as the $case$ combinator, except one branch is replaced by a hash.
The semantics of these combinators require that the first component of their input be $sL$ or $sR$ as appropriate and then they evaluate the available branch.
The $h : 𝟚^256$ values do not affect the semantics; they instead influence the Merkle root computation.

$
  \#(assertl s thin h) &≔ SHA256Block⟨tag_(case),⟨\#(s),h⟩⟩ \
  \#(assertr h thin t) &≔ SHA256Block⟨tag_(case),⟨h,\#(t)⟩⟩
$

Notice that we use $tag_(case)$ for the tags of the assertions.
During redemption, one can replace $case$ statements with appropriate assertions while still matching the committed Merkle root of the whole expression.

$ \#(case s thin t) = \#(assertl s thin \#(t)) = \#(assertr thin \#(s) thin t) $

As long as the assertions hold, the computation remains unchanged.
If an assertion fails, because you pruned off a branch that was actually necessary, then the computation fails and a transaction trying to redeem funds in that manner is invalid.

#note[
  The two assertion constructors retain the case commitment. Pruning preserves the commitment and, for recorded choices, evaluation on that trace. Successful Core program pruning also establishes canonical sharing and coverage on replay.

  #lean("lean/SimplicityCore/Spec/Term.lean", 24, "Term.assertl", 26, "Term.assertr")~·
  #lean("lean/SimplicityCore/Spec/MerkleRoot.lean",
    505, "Merkle.cmr_assertl_eq_case", 512, "Merkle.cmr_assertr_eq_case",
  )~·
  #lean("lean/SimplicityCore/Spec/Semantics.lean",
    90, "eval_assertl_sound", 100, "eval_assertr_sound",
  )~·
  #lean("lean/SimplicityCore/Spec/Prune.lean",
    58, "prune", 76, "prune_preserves_cmr", 101, "prune_preserves_eval_on_trace",
  )~·
  #lean("lean/SimplicityCore/Verification/PruneReplay.lean",
    365, "prune_core_program_into_sound", 379, "prune_bitcoin_program_into_sound", 390, "prune_elements_program_into_sound",
  )
]

Because failure is now a possible result during evaluation, we add a combinator $fail$ to allow one to develop programs that use assertions.

#align(center, infer([], $fail : A ⊢ B$))

$ \#(fail) ≔ SHA256Block⟨tag_(fail),⌊0⌋_(𝟚^512)⟩ $

#note[
  Modern fail carries 512 bits of entropy as two 256-bit halves. They affect its commitment while evaluation always fails. The displayed block is the all-zero special case for the payload.

  #lean("lean/SimplicityCore/Spec/Term.lean", 28, "Term.fail")~·
  #lean("lean/SimplicityCore/Spec/Digest.lean", 6, "Hash256")~·
  #lean("lean/SimplicityCore/Spec/MerkleRoot.lean", 254, "Merkle.cmrFail")~·
  #lean("lean/SimplicityCore/Spec/Semantics.lean", 246, "eval_fail_none")
]

When combined with the signature verification expression, one can build the equivalent of Bitcoin's `OP_CHECKSIGVERIFY` operation to assert that a signature is valid.

Degenerate assertions can also be used to enhance privacy by mixing entropy into Merkle roots of sub-expressions.
Given $t : A ⊢ B$ the expression

$ comp thin (pair thin (injl iden) thin unit) thin (assertl thin (take t) thin h) : A ⊢ B $

is semantically identical to $t$, but mixes $h$ into its Merkle root computation.
When used inside branches that are likely to be pruned, this prevents adversaries from effectively grinding out Simplicity expressions to see if they match the hash of the missing branch.

#note[
  Both the degenerate assertion and its unpruned version preserve the result. Choosing the failure commitment as the hidden hash makes their roots equal.

  #lean("lean/SimplicityCore/Spec/Paper/Examples.lean",
    80, "withEntropy", 98, "withEntropy_eval", 87, "withEntropy_cmr", 83, "withFail",
    101, "withFail_eval", 91, "withFail_cmr",
  )
]

The Merkle root of an expression does not commit to its types.
We use first-order unification~#cite(27) to perform type inference on Simplicity expressions, replacing any remaining type variables with the unit type.
Because the types of pruned branches are discarded, the inferred types may end up smaller than in the originally committed program.
When this happens, the memory requirements for evaluation with the Bit Machine may also decrease.

#note[
  The implementation proofs establish well-formed concrete type and node arenas on success. A full principal-typing theorem establishing a most general unifier (MGU) remains open. This also limits the claim about minimal witness types in §4.3.

  #lean("lean/SimplicityCore/Verification/InferCanonical.lean", 289, "infer_types_sound")~·
  #lean("lean/SimplicityCore/Verification/InferBuild.lean", 250, "infer_and_build_arena_sound")
]

== Witness Values <sec-4-3>

During redemption, the user must provide inputs, such as digital signatures and other witness data, in order to authorize a transaction.
Rather than passing this input as an argument to the Simplicity program, we embed such witness values directly into the Simplicity expressions using the $witness$ combinator.

#align(center, infer($b : B$, $witness b : A ⊢ B$))

Semantically, the witness combinator just denotes a constant function, which is something we can already write in core Simplicity.
The difference lies in its Merkle root computation.

$ \#(witness b) ≔ SHA256Block⟨tag_(witness),⌊0⌋_(𝟚^512)⟩ $

The value $b$ is not committed by the Merkle root.
This allows the user to set $witness$ value at redemption time, without affecting the expression's Merkle root.
Users can use $witness$ combinators at places where digital signatures are needed and at places where choices are made at redemption time.

#note[
  The witness value is available to the evaluator and contributes to identity and annotated roots. Its CMR is independent of the value.

  #lean("lean/SimplicityCore/Spec/Term.lean", 30, "Term.witness")~·
  #lean("lean/SimplicityCore/Spec/Semantics.lean", 20, "eval")~·
  #lean("lean/SimplicityCore/Spec/MerkleRoot.lean",
    253, "Merkle.cmrWitness", 500, "Merkle.cmr_witness_indep_value", 392, "Merkle.valueHash",
    260, "Merkle.imrWitness", 289, "Merkle.amrWitness",
  )
]

Using $witness$ combinators enhances privacy because they are pruned away when they occur in unused branches.
This leaves little evidence that there was an optional input at all.

The amount of witness data allowed at redemption time is limited at commitment time because each witness data type is finite and there can only be a finite number of witness combinators committed.
This limits the computational power of Simplicity.
For example, it is not possible to create a Simplicity program that allows hashing of an unbounded amount of witness data in order to validate a digital signature.
However, it is possible to create a Simplicity program that allows a large, but bounded, amount of witness data to be hashed that is more than will ever be needed in practice.
Thanks to pruning, only the code used to hash the amount of witness data that actually occurs need be provided at redemption time.

Type inference determines the minimal type for witness values.
This prevents them from being filled with unnecessary data.

The $witness$ combinator is not allowed to be used in jets.

== Extended Simplicity Semantics <sec-4-4>

In order to accommodate these extensions to core Simplicity, we need to broaden Simplicity's semantics.
We use a monad, $𝔐$, to capture the new effects of these extensions.

$ 𝔐(A) ≔ op("Trans") → A_⊥ $

This monad is a combination of an environment monad (also called a reader monad) with an exception monad.

This monad provides implicit access to a value of $op("Trans")$ type, which we define to be the type of transaction data for the particular blockchain.
During evaluation, it is filled with the transaction containing the input redeeming the Simplicity program being evaluated.
This is used to give semantics to the $sighash$ and other similar primitives.

The monad also adds a failure value to the result type, denoted by $⊥ : A_⊥$
This allows us to give semantics to assertions and $fail$.

Given an expression $t : A ⊢ B$, we denote this extended semantics by $semM(t): A → 𝔐(B)$.
The core Simplicity semantics are lifted in the natural way so that

$ semM(t)(a) = λ e : op("Trans"). ⟦t⟧(a) $

holds whenever $t$ is composed of only core Simplicity combinators.
The extended set of combinators have the following semantics

$
  semM(sighash)(a) &≔ λ e. op("MakeSigHash")(a, e) \
  semM(assertl s thin h)⟨sL (a),c⟩ &≔ λ e. semM(s)⟨a,c⟩(e) \
  semM(assertl s thin h)⟨sR (b),c⟩ &≔ λ e. ⊥ \
  semM(assertr h thin t)⟨sL (a),c⟩ &≔ λ e. ⊥ \
  semM(assertr h thin t)⟨sR (b),c⟩ &≔ λ e. semM(t)⟨b,c⟩(e) \
  semM(fail)(a) &≔ λ e. ⊥ \
  semM(witness b)(a) &≔ λ e. b
$

where $op("MakeSigHash")(a, e)$ is a function that returns a hash of a given transaction $e$ in accordance with the given SigHash type $a$.

#note[
  The evaluator takes the environment explicitly and returns an optional value. The core equality lifts total evaluation. The four assertion equations distinguish a matching tag from a failed assertion.

  #lean("lean/SimplicityCore/Spec/Semantics.lean", 11, "JetSem", 20, "eval", 53, "eval_core_eq")~·
  #lean("lean/SimplicityCore/Spec/Paper/Examples.lean", 110, "eval_pure")~·
  #lean("lean/SimplicityCore/Spec/Semantics.lean",
    226, "eval_assertl_left_ok", 231, "eval_assertl_right_none", 236, "eval_assertr_left_none",
    241, "eval_assertr_right_ok", 246, "eval_fail_none",
  )
]

The operational semantics are also extended to support our new combinators by providing the Bit Machine with access to the transaction data and by adding an explicit $bold("crash")$ instruction to support assertions and $fail$.

#note[
  The modern machine separates intentional abort from an invalid machine state. The translation theorem covers all sixteen constructors. Delegation through disconnect feeds the right child’s commitment to the left child while omitting it from the parent CMR. Eliminating delegation preserves evaluation.

  #lean("lean/SimplicityCore/Spec/BitMachine.lean", 193, "Program.abort", 354, "abort_correct")~·
  #lean("lean/SimplicityCore/Spec/Translate.lean",
    489, "translate_correct", 543, "translate_never_crashes",
  )~·
  #lean("lean/SimplicityCore/Spec/Term.lean", 31, "Term.disconnect")~·
  #lean("lean/SimplicityCore/Spec/MerkleRoot.lean",
    252, "Merkle.cmrDisconnect", 494, "Merkle.cmr_disconnect_indep_right",
  )~·
  #lean("lean/SimplicityCore/Spec/Semantics.lean",
    113, "elimDisconnect", 158, "elimDisconnect_hasNoDisconnect", 178, "eval_elimDisconnect",
  )
]

We note that the effects captured by our monad are commutative and idempotent.#footnote[We use the terms ‘commutative’ and ‘idempotent’ in the sense of King and Wadler~#cite(16) as opposed to the traditional category theoretic definition of an idempotent monad.]
While Simplicity's operational semantics implicitly specify an order of evaluation, the extended denotational semantics are independent of evaluation order.
This simplifies formal reasoning about Simplicity programs that use the extended semantics.
That said, we expect the majority of Simplicity program's sub-expressions to be written in core Simplicity whose denotational semantics contain no effects at all, making reasoning about them simpler still.

#note[
  For a fixed environment, swapping a pair swaps its results and repeating an expression duplicates its result. These equations also account for failure.

  #lean("lean/SimplicityCore/Spec/Paper/Examples.lean",
    106, "eval_deterministic", 114, "eval_comp", 117, "eval_pair", 122, "eval_pair_comm",
    127, "eval_pair_diag", 132, "eval_case", 138, "eval_take", 141, "eval_drop",
  )
]

== Using Simplicity Programs in Blockchains <sec-4-5>

Simplicity programs are Simplicity expressions of type $p : 𝟙 ⊢ 𝟙$, that may use any of our extended combinators.
Users transact by constructing their Simplicity program and computing its Merkle root $\#(p)$.
They have their counterparty create a transaction that sends funds to that hash.

Later, when a user wants to redeem their received funds, they create a transaction whose input contains a Simplicity program whose Merkle root matches the previous hash.
At this point they have the ability to set the witness values and prune any unneeded branches from $case$ expressions.
The witness combinators handle the program's effective inputs, so the program $p$ is evaluated at the value $⟨⟩ : 𝟙$.
No output is needed because the program can use assertions to fail in case of invalid witnesses.
If the execution completes successfully, without failing, the transaction is considered valid.

#note[
  The unit-to-unit theorem gives either success with the empty context or intentional abort. Network assembly has separate results for Bitcoin and Elements.

  #lean("lean/SimplicityCore/Spec/Translate.lean", 557, "translate_program_correct")~·
  #lean("lean/SimplicityCore/Verification/NetworkAssembly.lean",
    69, "assemble_bitcoin_program_into_sound", 95, "assemble_elements_program_into_sound",
  )
]

The basic signature program that mimics Bitcoin's basic signature program is composed of the following core Simplicity expressions

$
  op("checkSig") : op("Signature") × (op("PubKey") × 𝟚^256) ⊢ 𝟚 \
  op("pubKey") : A ⊢ op("PubKey")
$

where $op("checkSig")$ checks whether a given signature validates for a given public key and message hash, and $op("pubKey")$ returns a user's specific public key.

These expressions can be combined into a basic signature verification program.

$
  op("basicSigVerify") thin b thin c ≔ comp thin (pair thin (witness b) \
  (pair op("pubKey") thin (comp thin (witness c) thin sighash))) \
  (comp thin (pair op("checkSig") thin unit) thin (case fail unit))
$

#note[
  In the Elements example the public key is a constant word and the signature is a witness. The message combines the commitment of the digest program with its result. The signature check uses Schnorr and the signature can change without changing the program CMR.

  #lean("lean/SimplicityCore/Spec/Term.lean", 33, "Term.word")~·
  #lean("lean/SimplicityCore/Spec/Paper/Examples.lean",
    150, "basicVerify", 148, "sigHashRoot", 154, "basicVerify_eval", 164, "basicVerify_cmr",
  )~·
  #lean("lean/SimplicityCore/Spec/Jets/Secp256k1Curve.lean", 258, "Secp.checkSigVerify")~·
  #lean("lean/SimplicityCore/Verification/Secp256k1Ecmult.lean", 382, "checkSigVerify_sound")
]

Other, more complex programs can be built to perform multi-signature checks, to implement sophisticated smart contracts such as zero-knowledge contingent payments, or to create novel smart contracts.

= Results and Future Work <sec-5>

In many ways, Simplicity is best characterized by what features it leaves out rather than what features it contains.

- Simplicity has no state.
  Purely functional, expression-based languages facilitate equational reasoning about the semantics of expressions.
  For example, there are no concerns about aliased references to a global heap, so there is no need to work with separation logic or Hoare logic.
- Simplicity has no named variables.
  Using combinators lets us avoid dealing with binders and environments for bound variables.
  This helps keep our interpreter and static analyses simple and further eases equational reasoning about Simplicity expressions.
- Simplicity has no function types and therefore no higher-order functions.
  While it is possible to compute upper bounds of computation resources of expressions in the presence of function types, it likely that those bounds would be so far above their actual needs that such analysis would not be useful.
- Simplicity has no unbounded loops or recursion.
  It is possible to build smart contracts with state carried through loops using covenants~#cite(25), without requiring unbounded loops within Simplicity itself.
  Bounded loops, such as the 64 rounds needed by our SHA-256 implementation, can be achieved by unrolling the loop.
  Because of sub-expression sharing, this doesn't unreasonably impact program size.

#note[
  The 2017 generators used recursion in a host language, including Haskell. In this development a recursive Lean function builds the finite adder expression at each width.

  #lean("lean/SimplicityCore/Spec/Paper/Adders.lean", 39, "fullAdder", 58, "fullAdder_isCore")
]

#note[
  The shared Lean 4 specification proves agreement of denotational and operational semantics for all sixteen constructors, parameterized by the jet semantics and environment. The network proofs instantiate these interfaces.

  #lean("lean/SimplicityCore/Spec/Semantics.lean", 11, "JetSem", 20, "eval")~·
  #lean("lean/SimplicityCore/Spec/Translate.lean", 489, "translate_correct")~·
  #lean("lean/SimplicityCore/Verification/BitcoinExecution.lean", 533, "exec_into_bitcoin_refines_eval")~·
  #lean("lean/SimplicityCore/Verification/ElementsExecution.lean", 277, "exec_into_elements_refines_eval")
]

To validate the suitability of Simplicity, we will be building example smart contracts in a test blockchain or sidechain~#cite(4) application using Simplicity.

#note[
  The 2017 proposal concerned verification of a C implementation through a verified compiler. Track A here uses Hax, Charon and Aeneas to extract Rust into Lean 4 and proves source refinement for the core evaluator and jets under their input and resource hypotheses. Track B uses LNSym to verify linked AArch64 machine code independently of extraction. Its 59 exported and 6 internal functions cover 2,909 instructions under stated entry conditions. The full interpreter has a source proof only.

  #lean("lean/SimplicityCore/Verification/BitMachine.lean", 1361, "exec_into_refines_eval")~·
  #lean("lean/SimplicityCore/Verification/Jets.lean", 982, "exec_core_jet_refines")~·
  #lean("lean-bin/SimplicityBin/Program/Sha256.lean", 883, "text_program")~·
  #lean("lean-bin/SimplicityBin/Sha256Compress.lean", 482, "compress_machine_code_correct")~·
  #lean("lean-bin/SimplicityBin/CoreJets.lean", 384, "r4s_jet_sha_256_block_correct")
]

Simplicity is designed as a low-level language interpreted by blockchain software.
We anticipate higher-level languages will be used for development and compiled to Simplicity.
Ivy~#cite(10) and the #box[$Σ$-State] Authentication Language~#cite(11), are existing efforts that may be suitable for being compiled to Simplicity.
If these higher-level languages come with formal semantics of their own, we will have the opportunity to prove correct the compiler to Simplicity for these languages.

#note[
  The paper also described library-based generation in Haskell. Lean supplies a constructive generator for arbitrary finitary functions, with the size caveat in §2.4.

  #lean("lean/SimplicityCore/Spec/Term.lean", 151, "reifyCore")
]

= Conclusion <sec-6>

We have defined a new language designed to be used for crypto-currencies and blockchains.
It could be deployed in new blockchain applications, including sidechains~#cite(4), or possibly in Bitcoin itself.
Simplicity has the potential to be used in any application where finitary programs need to be transported and executed under potentially adversarial conditions.

Our language is bounded, without loops, but is expressive enough to represent any finitary function.
These constraints allow for general purpose static analysis that can effectively bound the amount of computational resources needed by a Simplicity program prior to execution.

Simplicity has simple, functional semantics, which make formal reasoning with software proof assistants relatively easy.
This provides the means for people who develop smart contract to formally verify the correctness of their programs.

We have written several low-level functions in Simplicity such as addition, subtraction, and multiplication for various finite-bit words and formally verified their correctness.
With these we have built mid-level functions such as elliptic curve addition and multiplication, ECDSA signature validation, and a SHA-256 compression function.
This is already sufficient to create simple single and multi-signature verification programs in Simplicity.
We have formally verified our SHA-256 compression function is correct and have plans to formally verify the remaining functions.

#note[
  These final sentences report the original project’s results and plans. The current proofs cover compression as described at @thm-2-3, arithmetic jets, elliptic curve operations and Schnorr verification.

  #lean("lean/SimplicityCore/Spec/SHA256.lean", 189, "SHA256.compress_eq_schedule_fold")~·
  #lean("lean/SimplicityCore/Verification/JetsWord.lean", 167, "multiply_refines")~·
  #lean("lean/SimplicityCore/Verification/Secp256k1Ecmult.lean",
    286, "ecmult_correct", 347, "bip0340Verify_sound",
  )
]

#pagebreak(weak: true)
= Simplicity Semantics in Lean 4 <sec-a>

#note[
  This appendix replaces the original Coq listing with exact excerpts from the Lean 4 specification using only Init. Ty gives the grammar and Sem its interpretation. Term includes the modern constructors so that the core restriction and the impossible cases of evalCore are visible. The excerpts use the surrounding Simplicity namespace and the existing word and digest definitions.

  #lean("lean/SimplicityCore/Spec/Ty.lean", 13, "Ty", 23, "Ty.Sem", 51, "Ty.word")~·
  #lean("lean/SimplicityCore/Spec/Digest.lean", 6, "Hash256")~·
  #lean("lean/SimplicityCore/Spec/Term.lean", 11, "Term", 42, "Term.IsCore", 50, "Term.evalCore")
]

// Anchor excerpts to declarations so unrelated edits above them do not shift slices.
#let excerpt(file, start, stop) = {
  let path = "lean/SimplicityCore/Spec/" + file
  let source = read("/rust/crates/core/proofs/" + path)
  let first = source.position(start)
  let last = source.position(stop)
  assert(first != none and last != none and first < last, message: "Appendix A boundaries changed")
  block(width: 100%, above: 0.8em, inset: (left: 8pt), stroke: (left: 1pt + luma(210)))[
    #link(repo + "/rust/crates/core/proofs/" + path, text(font: "JuliaMono", size: 7.5pt)[Spec/#file])
    #v(0.35em)
    #set text(size: 9.5pt)
    #set par(leading: 0.44em)
    #raw(source.slice(first, last).trim(), block: true)
  ]
}

#excerpt("Ty.lean", "/-- Simplicity's finite type system", "/-- Bit-width of a Simplicity type")
#excerpt("Term.lean", "/-- Intrinsically-typed", "/-- Constant core term")

#pagebreak(weak: true)
= Full Word Adders in Simplicity <sec-b>

Below we recursively define Simplicity programs for ripple-carry full-adders for any $2^n$-bit word size.
A full-adder takes two $n$-bit words and a carry-in bit as inputs and returns a carry-out bit and an $n$-bit word.

$
  op("full-adder")_n &: (𝟚^n × 𝟚^n) × 𝟚 ⊢ 𝟚 × 𝟚^n \
  op("full-adder")_1 &≔ comp thin (pair thin (take op("half-adder")) thin (drop iden)) \
  &quad (comp thin (pair thin (take thin (take iden)) \
  &#h(3em) (comp thin (pair thin (take thin (drop iden)) thin (drop iden)) \
  &#h(4em) op("half-adder"))) \
  &quad quad (pair thin (case thin (drop thin (take iden)) thin (injr unit)) \
  &#h(3em) (drop thin (drop iden)))) \
  op("full-adder")_(2n) &≔ comp thin (pair thin (take thin (pair thin (take thin (take iden)) \
  &#h(4em) (drop thin (take iden)))) \
  &quad quad (comp thin (pair thin (take thin (pair thin (take thin (drop iden)) \
  &#h(6em) (drop thin (drop iden)))) \
  &#h(4em) (drop iden)) \
  &#h(3em) op("full-adder")_n)) \
  &quad (comp thin (pair thin (drop thin (drop iden)) \
  &#h(3em) (comp thin (pair thin (take iden) \
  &#h(5em) (drop thin (take iden))) \
  &#h(4em) op("full-adder")_n)) \
  &quad quad (pair thin (drop thin (take iden)) \
  &#h(3em) (pair thin (drop thin (drop iden)) thin (take iden))))
$

#note[
  The zero index gives the one-bit circuit. At each successor index the low halves supply the carry for the high halves.

  #lean("lean/SimplicityCore/Spec/Paper/Adders.lean",
    39, "fullAdder", 58, "fullAdder_isCore", 62, "wordValue", 65, "wordValue_pair",
  )
]

#theorem("B")[Full Adder Correct][
  Let $n$ be a power of two.
  Let $a, b : 𝟚^n$ be two $n$-bit words.
  Let $c : 𝟚$ be a bit.
  Then

  $ ⌈x⌉_𝟚 ⋅ 2^n + ⌈y⌉_(𝟚^n) = ⌈a⌉_(𝟚^n) + ⌈b⌉_(𝟚^n) + ⌈c⌉_𝟚 $

  where

  $ ⟦op("full-adder")⟧⟨⟨a,b⟩,c⟩ = ⟨x,y⟩ $
] <thm-b-1>

#note[
  @thm-b-1 holds at every power-of-two width. The result is an equality in natural numbers including the outgoing carry. A second theorem connects the carry-first interface to the addition jet.

  #lean("lean/SimplicityCore/Spec/Paper/Adders.lean", 71, "fullAdder_correct") <lean-thm-b-1>~·
  #lean("lean/SimplicityCore/Spec/Paper/Adders.lean", 92, "carryFirst", 95, "carryFirst_isCore")~·
  #lean("lean/SimplicityCore/Spec/Jets/Word.lean", 128, "WordJet.sum")~·
  #lean("lean/SimplicityCore/Spec/Paper/Adders.lean", 99, "fullAdder_eq_sum")
]

#note[
  The 2017 text also reports a general multiplication proof. Here the multiplication refinement concerns supported jet widths. It does not establish a recursive multiplier circuit theorem for arbitrary widths.

  #lean("lean/SimplicityCore/Spec/Jets/Word.lean", 139, "WordJet.product")~·
  #lean("lean/SimplicityCore/Verification/JetsWord.lean", 167, "multiply_refines")
]

= Tail Composition Optimization <sec-c>

We define a variant of the translation of Simplicity to the Bit Machine, $bm(⋅)$, to add a tail composition optimization (TCO).
This optimization moves the $bold("dropFrame")$ instruction earlier, potentially reducing the memory requirements for execution by the Bit Machine.
This is analogous to the tail call optimization found in other languages.
Our new definition will be a pair of mutually recursive functions, $tcoff(⋅)$ and $tcon(⋅)$.

The definition of $tcoff(⋅)$ is identical to that of $bm(⋅)$, replacing $bm(⋅)$ by $tcoff(⋅)$, except for the $tcoff(comp s thin t : A ⊢ C)$ clause which is given below.

$
  tcoff(comp s thin t : A ⊢ C) ≔ bold("newFrame")(bitSize(B)); \
  tcoff(s : A ⊢ B); bold("moveFrame"); tcon(t : B ⊢ C)
$

In the tail position of the $comp$ combinator, we removed the $bold("dropFrame")$ instruction and call $tcon(⋅)$ instead.
The definition of $tcon(⋅)$ is given in @figure-4.

#figure([
  #set text(size: 9.5pt)
  $
    tcon(iden : A ⊢ A) &≔ bold("copy")(bitSize(A)); bold("dropFrame") \
    tcon(comp s thin t : A ⊢ C) &≔ bold("newFrame")(bitSize(B)); tcon(s : A ⊢ B); \
    &quad bold("moveFrame"); tcon(t : B ⊢ C) \
    tcon(unit : A ⊢ 𝟙) &≔ bold("dropFrame") \
    tcon(injl t : A ⊢ B + C) &≔ bold("write")(mono("0")); bold("skip")(padl(B,C)); tcon(t : A ⊢ B) \
    tcon(injr t : A ⊢ B + C) &≔ bold("write")(mono("1")); bold("skip")(padr(B,C)); tcon(t : A ⊢ C) \
    tcon(case s thin t : (A + B) × C ⊢ D) &≔ "match "bold("read")" with" \
    &quad mono("0") → bold("fwd")(1 + padl(A,B)); \
    &quad quad tcon(s : A × C ⊢ D) \
    &quad mono("1") → bold("fwd")(1 + padr(A,B)); \
    &quad quad tcon(t : B × C ⊢ D) \
    tcon(pair s thin t : A ⊢ B × C) &≔ tcoff(s : A ⊢ B); tcon(t : A ⊢ C) \
    tcon(take t : A × B ⊢ C) &≔ tcon(t : A ⊢ C) \
    tcon(drop t : A × B ⊢ C) &≔ bold("fwd")(bitSize(A)); tcon(t : B ⊢ C)
  $
], caption: [Operational semantics for Simplicity using the Bit Machine with TCO.]) <figure-4>

#note[
  The paper defines the off and on translations as two mutually recursive functions. Lean uses one recursive function, tcoTranslate, with a Boolean flag. The wrappers translateOff and translateOn set the flag to false and true, respectively. @thm-c-1 is proved for core expressions in Lean 4 using only Init. The Appendix B and C results belong to the Simplicity.Paper namespace.

  #lean("lean/SimplicityCore/Spec/Paper/TailComposition.lean", 19, "tcoTranslate", 40, "translateOff", 42, "translateOn")~·
  #lean("lean/SimplicityCore/Spec/Paper/TailComposition.lean", 209, "Simplicity.Paper.tco_translate_correct") <lean-thm-c-1>
]

#theorem("C")[Correctness of TCO Operational Semantics][
  Let $t : A ⊢ B$ be any Simplicity expression.
  Let $v : A$ be any value of type $A$.
  Initialize a Bit Machine with

  - the value $⌜v⌝_A$ as the only frame on the read-frame stack with its cursor at the beginning of the frame, and
  - the value $mono("[?]")^(bitSize(B))$ as the only frame on the write-frame stack with its cursor at the beginning of the frame.

  After executing the instructions $tcoff(t : A ⊢ B)$, the final state of the Bit Machine has

  - the value $⌜v⌝_A$ as the only frame on the read-frame stack with its cursor at the beginning of the frame, and
  - the value $⌜⟦t⟧(v)⌝_B$ as the only frame on the write-frame stack with its cursor at the end of the frame.

  In particular, the Bit Machine never crashes during this execution.
] <thm-c-1>

The proof proceeds by establishing that the machine state transformation induced by executing the instructions

$ tcoff(t : A ⊢ B); bold("dropFrame") $

and the instructions

$ tcon(t : A ⊢ B) $

are identical.

#note[
  The equality holds in a context containing the encoded input and room for the output. On-mode pops the active read frame. A saved frame is needed for that pop to succeed.

  #lean("lean/SimplicityCore/Spec/Paper/TailComposition.lean",
    197, "translateOff_dropFrame", 179, "translateOff_correct", 184, "translateOn_correct",
    189, "translateOn_running", 203, "translateOff_never_crashes",
  )
]

We would like an improved static analysis of the memory use of this TCO execution.
@figure-5 defines the static analysis $cellBnd^(op("tco"))(t : A ⊢ B)$ which bounds the memory use of the TCO execution.
The static analysis becomes somewhat more intricate with the more complex translation.

#note[
  @thm-c-2 also has a Lean 4 proof using only Init. @figure-5 computes two components for each term and takes their maximum for the initial budget.

  #lean("lean/SimplicityCore/Spec/Paper/TailBounds.lean",
    15, "tcoExtra", 32, "tcoTotalCells",
  )~·
  #lean("lean/SimplicityCore/Spec/Paper/TailBounds.lean", 240, "Simplicity.Paper.tco_cellBound_correct") <lean-thm-c-2>
]

#figure([
  #set text(size: 9pt)
  $
    ecbTco(iden : A ⊢ A) &≔ ⟨0,0⟩ \
    ecbTco(comp s thin t : A ⊢ C) &≔ "let "⟨n_1,n_2⟩ = ecbTco(s : A ⊢ B)" in" \
    &quad "let "⟨m_1,m_2⟩ = ecbTco(t : B ⊢ C)" in" \
    &quad "let "b = bitSize(B)" in" \
    &quad ⟨max(b + n_1, m_1, b + m_2),b + n_2⟩ \
    ecbTco(unit : A ⊢ 𝟙) &≔ ⟨0,0⟩ \
    ecbTco(injl t : A ⊢ B + C) &≔ ecbTco(t : A ⊢ B) \
    ecbTco(injr t : A ⊢ B + C) &≔ ecbTco(t : A ⊢ C) \
    ecbTco(case s thin t : (A + B) × C ⊢ D) &≔ "let "⟨n_1,n_2⟩ = ecbTco(s : A × C ⊢ D)" in" \
    &quad "let "⟨m_1,m_2⟩ = ecbTco(t : B × C ⊢ D)" in" \
    &quad ⟨max(n_1, m_1),max(n_2, m_2)⟩ \
    ecbTco(pair s thin t : A ⊢ B × C) &≔ "let "⟨n_1,n_2⟩ = ecbTco(s : A ⊢ B)" in" \
    &quad "let "⟨m_1,m_2⟩ = ecbTco(t : A ⊢ C)" in" \
    &quad ⟨m_1,max(n_1, n_2, m_2)⟩ \
    ecbTco(take t : A × B ⊢ C) &≔ ecbTco(t : A ⊢ C) \
    ecbTco(drop t : A × B ⊢ C) &≔ ecbTco(t : B ⊢ C)
  $

  $
    cellBnd^(op("tco"))(t : A ⊢ B) &≔ "let "⟨n_1,n_2⟩ = ecbTco(t : A ⊢ B)" in" \
    &quad bitSize(A) + bitSize(B) + max(n_1, n_2)
  $
], caption: [Definition of $cellBnd^(op("tco"))$.]) <figure-5>

#theorem("C")[Static Analysis of Cell Usage with TCO][
  Let $t : A ⊢ B$ be any Simplicity expression.
  Let $v : A$ be any value of type $A$.
  Initialize a Bit Machine as specified in @thm-c-1.
  The maximum number of cells in both stacks of the Bit Machine at any point during the execution of $tcoff(t : A ⊢ B)$ from this initial state never exceeds $cellBnd^(op("tco"))(t : A ⊢ B)$.
] <thm-c-2>

The proof proceeds by establishing that the additional memory used by $tcoff(t : A ⊢ B)$ and $tcon(t : A ⊢ B)$ in any machine state is no more than $max(n_1, n_2)$ and $max(n_1 - m, n_2)$ respectively where $⟨n_1,n_2⟩ = ecbTco(t : A ⊢ B)$ and $m$ is the number of cells in the active read frame before executing $tcon(t : A ⊢ B)$.

#note[
  The two bounds apply to every visited state. For core terms the admission calculation yields the clipped total cell bound. This agreement concerns arithmetic. The high-level rust4simplicity spend evaluator in trace.rs is outside extraction and both verification tracks.

  #lean("lean/SimplicityCore/Spec/Paper/TailBounds.lean",
    229, "translateOff_cellBound", 234, "translateOn_cellBound", 267, "tcoExtra_admission",
    272, "Simplicity.Paper.tcoTotalCells_admission",
  )
]

There is a possibility for a head composition optimization where the $bold("newFrame(n)")$ instruction is delayed in order to potentially save memory.
It is unclear to us if this is worth the added complexity, so we have not pursued this yet.

#heading(numbering: none)[Acknowledgements] <acknowledgements>

Thank you to Shannon Appelcline for his help editing this paper.

#heading(numbering: none)[References] <references>

// Preserve the original order, including the four uncited entries.
#let entry(n, body) = block(width: 100%, breakable: false)[
  #set text(size: 10pt)
  #set par(justify: false)
  #grid(columns: (2.5em, 1fr), [*\[#n\]*], body)
]

#entry(1)[G. Andresen. BIP16: Pay to script hash. Bitcoin Improvement Proposal, 2012. #link("https://github.com/bitcoin/bips/blob/master/bip-0016.mediawiki").] <ref-1>

#entry(2)[A. W. Appel. Verification of a cryptographic primitive: ‘-256. _ACM Trans. Program. Lang. Syst._, 37(2):7:1–7:31, April 2015.] <ref-2>

#entry(3)[A. W. Appel. Verifiable C. #link("http://vst.cs.princeton.edu/download/VC.pdf"), July 2016.] <ref-3>

#entry(4)[A. Back, M. Corallo, L. Dashjr, M. Friedenbach, G. Maxwell, A. Miller, A. Poelstra, J. Timón, and P. Wuille. Enabling blockchain innovations with pegged sidechains, 2014. #link("https://www.blockstream.com/sidechains.pdf").] <ref-4>

#entry(5)[K. Bhargavan, A. Delignat-Lavaud, C. Fournet, A. Gollamudi, G. Gonthier, N. Kobeissi, N. Kulatova, A. Rastogi, T. Sibut-Pinote, N. Swamy, and S. Zanella-Béguelin. Formal verification of smart contracts: Short paper. In _Proceedings of the 2016 ACM Workshop on Programming Languages and Analysis for Security_, PLAS ’16, pages 91–96, New York, NY, USA, 2016. ACM.] <ref-5>

#entry(6)[bitcoinwiki. Script. #link("https://en.bitcoin.it/w/index.php?title=Script&oldid=61707"), 2016.] <ref-6>

#entry(7)[BtcDrak, M. Friedenbach, and E. Lombrozo. BIP112: Checksequenceverify. Bitcoin Improvement Proposal, 2015. #link("https://github.com/bitcoin/bips/blob/master/bip-0112.mediawiki").] <ref-7>

#entry(8)[V. Buterin. CRITICAL UPDATE Re: DAO Vulnerability. #link("https://blog.ethereum.org/2016/06/17/critical-update-re-dao-vulnerability/"), June 2016.] <ref-8>

#entry(9)[Certicom Research. Standards for Efficient Cryptography 2: Recommended Elliptic Curve Domain Parameters. Standard SEC2, Certicom Corp., Mississauga, ON, USA, September 2000.] <ref-9>

#entry(10)[Chain. Announcing ivy playground, May 2017. #link("https://blog.chain.com/announcing-ivy-playground-395364675d0a").] <ref-10>

#entry(11)[A. Chepurnoy. $σ$-state authentication language, an alternative to bitcoin script. Poster Session at the 21st International Conference on Financial Cryptography and Data Security, April 2017.] <ref-11>

#entry(12)[Ethereum. Solidity Documentation: Release 0.4.14. #link("https://media.readthedocs.org/pdf/solidity/develop/solidity.pdf"), June 2017.] <ref-12>

#entry(13)[G. Gentzen. Investigations into logical deduction. In M.E. Szabo, editor, _The collected papers of Gerhard Gentzen_, Studies in logic and the foundations of mathematics, chapter 3. North-Holland Pub. Co., 1969.] <ref-13>

#entry(14)[S. Goldfeder, J. Bonneau, R. Gennaro, and A. Narayanan. Escrow protocols for cryptocurrencies: How to buy physical goods using bitcoin. #link("http://fc17.ifca.ai/preproceedings/paper_122.pdf"), April 2017. To appear in the proceedings of the 21st International Conference on Financial Cryptography and Data Security.] <ref-14>

#entry(15)[Bitcoin Developer Guide. Signature hash types, 2014. #link("https://bitcoin.org/en/developer-guide#signature-hash-types").] <ref-15>

#entry(16)[D. J. King and P. Wadler. _Combining Monads_, pages 134–143. Springer London, London, 1993.] <ref-16>

#entry(17)[J. Lau. BIP114: Merkelized abstract syntax tree. Bitcoin Improvement Proposal, 2016. #link("https://github.com/bitcoin/bips/blob/master/bip-0114.mediawiki").] <ref-17>

#entry(18)[X. Leroy. Formal verification of a realistic compiler. _Communications of the ACM_, 52(7):107–115, 2009.] <ref-18>

#entry(19)[G. Maxwell. Zero-knowledge contingent payment, 2011. #link("https://en.bitcoin.it/wiki/Zero_Knowledge_Contingent_Payment").] <ref-19>

#entry(20)[S. Nakamoto. Bitcoin: A peer-to-peer electronic cash system. #link("http://bitcoin.org/bitcoin.pdf"), November 2008.] <ref-20>

#entry(21)[S. Nakamoto. misc changes. #link("https://github.com/bitcoin/bitcoin/commit/4bd188c4383d6e614e18f79dc337fbabe8464c82"), August 2010. #link("https://bitcoin.svn.sourceforge.net/svnroot/bitcoin/trunk@131").] <ref-21>

#entry(22)[S. Nakamoto. Re: Transactions and Scripts: DUP HASH160 ... EQUALVERIFY CHECKSIG. #link("https://bitcointalk.org/index.php?topic=195.msg1611#msg1611"), June 2010.] <ref-22>

#entry(23)[National institute of standards and technology. FIPS pub 186-4 federal information processing standards publication digital signature standard (dss). 2013.] <ref-23>

#entry(24)[National institute of standards and technology. FIPS 180-4, secure hash standard, federal information processing standard (FIPS), publication 180-4. Technical report, DEPARTMENT OF COMMERCE, August 2015.] <ref-24>

#entry(25)[R. O'Connor. Covenants in elements alpha, 2016. Blog post, #link("https://blockstream.com/2016/11/02/covenants-in-elements-alpha.html").] <ref-25>

#entry(26)[Parity. The multi-sig hack: A postmortem, July 2017. #link("https://paritytech.io/blog/the-multi-sig-hack-a-postmortem.html").] <ref-26>

#entry(27)[M. S. Paterson and M. N. Wegman. Linear unification. _Journal of Computer and System Sciences_, 16(2):158~–~167, 1978.] <ref-27>

#entry(28)[C. P. Schnorr. Efficient identification and signatures for smart cards. In _Proceedings of CRYPTO ’89_, 1989.] <ref-28>

#entry(29)[The Coq Development Team. The Coq Proof Assistant Reference Manual: Version 8.6. #link("https://coq.inria.fr/refman/"), 2016.] <ref-29>

#entry(30)[P. Todd. BIP65: Op_checklocktimeverify. Bitcoin Improvement Proposal, 2014. #link("https://github.com/bitcoin/bips/blob/master/bip-0065.mediawiki").] <ref-30>

#entry(31)[G. Wood. Ethereum: A secure decentralised generalised transaction ledger, 2014. #link("http://gavwood.com/paper.pdf").] <ref-31>

#entry(32)[C. Yarvin, P. Monk, A. Dyudin, and R. Pasco. Urbit: A solid-state interpreter, May 2016. #link("http://media.urbit.org/whitepaper.pdf").] <ref-32>
