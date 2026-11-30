# Countable Boolean algebras are faithfully Borel complete

This project formalizes the main result of *Boolean algebras are faithfully Borel complete*, by David Gonzalez, Matthew Harrison-Trainor, Antonio Montalbán, and Pierre Simon. The proof uses Lean 4.36.0 and its standard library. [Manuscript](BooleanAlgebrasFaithfullyBorelComplete.pdf)

## The theorem

There is a single Borel map that assigns a Boolean algebra to every simple graph on the natural numbers. Each algebra also has the natural numbers as its underlying set. The map has two properties.

1. Two graphs are isomorphic if and only if their Boolean algebras are isomorphic.
2. For every Borel family of graphs closed under isomorphism, the family of **all** Boolean algebras isomorphic to an image of a graph in that family is Borel. This closure under isomorphism is the *saturation* of the image.

The graph theorem has no hypotheses. Its Lean name is `FaithfulBorel.booleanAlgebras_faithfullyBorelComplete`. The independent specification defines Borel sets using adjacency tests for graphs and order tests for Boolean algebras. [Reference statement](BooleanAlgebrasFaithfullyBorelComplete.lean#L66)

The project also proves a theorem for arbitrary model classes. Every isomorphism-invariant Borel class of structures on the natural numbers in a countable finitary relational language admits a Borel reduction to Boolean algebras whose range has Borel isomorphism-saturation. [`FaithfulBorel.booleanAlgebras_faithfullyBorelCompleteForModelClasses`](FaithfulBorel436.lean#L21448)

## Verify the proof

With Lean and Lake installed, run the following command from the project root. The [toolchain file](lean-toolchain) pins Lean to version 4.36.0. All imports come from the project or the Lean distribution.

```sh
lake build
```

The default target builds the proof, checks the graph theorem against the independent specification, and checks the model-class theorem. It audits the axioms of both declarations. Each uses only `propext`, `Classical.choice`, and `Quot.sound`. A dependency on `sorryAx` or any additional axiom fails the build. [Verification code](ComparatorChallenge.lean)

On Linux with `bubblewrap` installed, you can also run Lake Comparator on the graph theorem. [Comparator configuration](comparator.json)

```sh
lake comparator --config comparator.json
```

## How the proof works

The construction encodes embeddings between finite graphs in a countable monoid. A rigid form of Ketonen’s theorem represents monoid elements by Boolean algebras and represents addition by products. The graph map assembles these algebras into a one-point sum. Analytic separation then gives the Borel saturation property for invariant graph families. The model-class theorem follows by composing with a faithful coding of relational structures into graphs. [Lean proof](FaithfulBorel436.lean)
