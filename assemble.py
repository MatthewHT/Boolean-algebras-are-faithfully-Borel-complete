from pathlib import Path
import re

root = Path(__file__).resolve().parent
header = """import Std

/-!
# Faithful Borel completeness of countable Boolean algebras

This file accompanies a reading of Sections 3 and 4 of the supplied draft
by Gonzalez, Harrison-Trainor, Montalbán and Simon. It uses Lean 4.15.0
and its standard library. Run `lean FaithfulBorel.lean` to check it.

## Counterexample to the coding as written

`FaithfulBorel.LiteralCoding.literal_coding_counterexample` proves that the
prescribed map identifies the disjoint union of triangles and the disjoint
union of edges when the embedding rules include same-size identities. The
proof uses the direct-product law for the assigned Boolean factors. It is
independent of graph universality, analytic separation, and `Section4Data`.

Let u be an inclusion from a 6k-vertex prefix to the next 6k+6-vertex prefix
of either graph. It factors through two graphs U and V on 6k+2 vertices.
The two added vertices form an edge in U and are isolated in V. Each old
vertex has a neighbor, so U and V are nonisomorphic. By composition and
commutativity, adding the label of either intermediate identity to [u]
fixes [u]. By the mismatch rule the sum of those identities is E₀, hence
[u] + E₀ = [u]. At the target of u, the identities of the target and of the
edgeless graph of the same size also sum to E₀. Composing u with the first
and mismatching it with the second gives [u] + E₀ = E₆. Thus [u] = E₆.

The six-factor Boolean products in the two constructions are therefore
isomorphic at every block. Regrouping produces an isomorphism of their
one-point sums. One input graph contains a triangle and the other has none.
The obstruction concerns this coding. It leaves the general Boolean-algebra
completeness assertion open in this formalization.

## What the file proves

* `OnePoint.graphSum_borel` constructs Definition 4.1 for any fixed table
  of normalized nontrivial countable Boolean factors and proves measurability.
* `iso_iff_backAndForth` identifies exactly the finite-prefix coherence
  needed to recover a graph isomorphism.
* `candidateRange_borel` and `candidateRange_iso` prove the descriptive
  part of Lemma 4.4 for a family of closed infinitary block tests.
* `booleanAlgebras_faithfullyBorelComplete_of_section4` assembles the
  argument given an actual `Section4Data`, graph universality and analytic
  separation. Its arguments are displayed explicitly in its type.

The main positive declarations are in namespace `FaithfulBorel`.
The finite-graph calculations at the end use the composition rule on
identical middle graphs and the mismatch rule on nonisomorphic middle
graphs. They allow identity embeddings, which Section 3 includes when
read as quantifying over all finite induced embeddings.
-/
"""

modules = [
    ("Measurability in the coding spaces", "Foundations"),
    ("Coherent finite embeddings and their union", "BackAndForth"),
    ("Finite prefixes of a graph isomorphism", "FinitePrefixConverse"),
    ("Codes for graphs, Boolean algebras and countable model classes", "Presentations"),
    ("Definition 4.1 and its Borel measurability", "OnePoint"),
    ("Regrouping finite consecutive products in one-point sums", "Regroup"),
    ("A finite support bound for the reverse implication", "PrefixBound"),
    ("Stable complements and cancellation of a separated label", "StableRemainders"),
    ("Fixed infinitary tests on principal factors", "ScottTests"),
    ("The candidate range in Lemma 4.4", "RangeClass"),
    ("The maximal ideal test", "MaximalIdeal"),
    ("Constructing a cofinal chain inside the candidate class", "CofinalPrefixes"),
    ("Composition through the class of countable graphs", "Composition"),
    ("The conditional theorem and its structural hypotheses", "Main"),
    ("Why coherence matters in Lemma 4.3", "Obstruction"),
    ("A collision of marked finite embeddings", "ZeroLength"),
    ("The error label forced by two factorizations", "ErrorCollapse"),
    ("Finite restrictions and their labels", "LiteralPrefix"),
    ("Two nonisomorphic graphs with identical six-stage labels", "PositiveExamples"),
    ("Realizing a finite sum of labels by a product of factors", "BlockLabels"),
    ("Counterexample to isomorphism reflection for the literal map", "LiteralConclusion"),
]

def assemble(parts, target):
    chunks = [header]
    for heading, name in parts:
        contents = (root / (name + ".lean")).read_text(encoding="utf-8-sig")
        contents = re.sub(r"^import [^\n]+\n", "", contents, flags=re.M)
        chunks.extend(["/-! ## " + heading + " -/", contents.strip()])
    target.write_text("\n\n".join(chunks) + "\n", encoding="utf-8")

if __name__ == "__main__":
    assemble(modules, root / "Combined.lean")
