from pathlib import Path
import re


root = Path(__file__).resolve().parent
modules = [
    "Foundations", "BackAndForth", "FinitePrefixConverse", "Presentations",
    "OnePoint", "Regroup", "PrefixBound", "BlockLabels", "StrictPresentation",
    "StrictCountability", "StrictDetection", "StrictTiling", "StrictQuotient",
    "StrictCancel", "StrictForward", "StrictPrincipal", "RelativePieces",
    "StrictCoherence", "StrictReflection", "StrictLadder", "RangeClass",
    "MaximalIdeal", "ScottTests", "ExactRange", "StrictLimit", "StrictLimitSum",
    "StreamPresentation", "Exhaustion", "ExhaustionStream", "StrictReconstruct",
    "ExactImage", "RealizationTable", "KetonenInterface", "Composition", "StrictMain",
    "ScottBackForth", "ScottConstruction", "ManuscriptTheorem",
]

headings = {
    "Foundations": "Borel spaces and measurable maps",
    "Presentations": "Graphs, Boolean orders and classes of countable structures",
    "OnePoint": "The one-point sum as a Borel map on codes",
    "StrictPresentation": "Section 3. The monoid of strictly size-increasing embeddings",
    "StrictDetection": "Detecting overlaps, boundaries and actual labeled maps",
    "StrictTiling": "Reading a contiguous sequence of intervals",
    "StrictForward": "Lemma 4.2. The alternating common refinement",
    "StrictPrincipal": "The Boolean factor of a finite interval",
    "StrictCoherence": "Recovering the two-step composite from stable complements",
    "StrictLadder": "Lemma 4.3. Reflection of graph isomorphism",
    "ExactRange": "Lemma 4.4. Borel recognition by exact relative factors",
    "StrictLimit": "The graph obtained as the direct limit of the recovered chain",
    "Exhaustion": "Reconstructing an algebra from a cofinal chain in a maximal ideal",
    "StrictReconstruct": "Every algebra passing the test lies in the saturated range",
    "ExactImage": "Every graph sum passes the test",
    "RealizationTable": "Choosing the Boolean factors of the reduction",
    "KetonenInterface": "Applying the rigid Ketonen theorem to the concrete countable conical monoid",
    "Composition": "Composition of faithful reductions through graphs",
    "StrictMain": "The faithful graph reduction and the completeness theorem",
    "ScottBackForth": "Building an isomorphism by countable back-and-forth",
    "ScottConstruction": "Scott sentences for the fixed countable Boolean factors",
    "ManuscriptTheorem": "Theorem 1.1 under the rigid Ketonen and descriptive-set-theoretic inputs",
}

header = """import Std

/-!
# Faithful Borel completeness of countable Boolean algebras

This file formalizes the finite-embedding monoid and the reduction in Sections
3 and 4 of `faithfully-borel-complete.tex` by David Gonzalez, Matthew
Harrison-Trainor, Antonio Montalbán and Pierre Simon. Each embedding generator
has strictly increasing size. Touching generators compose at identical
labeled middle graphs. Errors have positive degree, and the empty word is zero.
Lean constructs the monoid as a quotient of finite words by the addition
rules and proves the label detection and cancellation facts used in Section 4.

Run `lean FaithfulBorel.lean` with Lean 4.15.0. Only Lean's standard library
is imported.

## Proof and scope

* `StrictPresentation.Detection.recover_remainder` extracts the actual
  labeled embedding filling the interval in a prefix equation.
* `FaithfulBorel.StrictForward.graphSumIso` proves preservation of
  isomorphism, and `FaithfulBorel.StrictLadder.strict_reflect` proves
  reflection by recovering coherent finite embeddings.
* `FaithfulBorel.exact_range_iff` proves that the Borel test from Lemma 4.4
  defines exactly the isomorphism saturation of the range. The test specifies
  the factor below the difference between successive prefix elements.
* The fixed factors used in the range test have Scott sentences by a
  construction and a countable back-and-forth proof included below.
* `FaithfulBorel.booleanAlgebras_faithfullyBorelComplete` combines the
  reduction with faithful Borel completeness of graphs and analytic separation.

The algebraic input is the rigid Ketonen theorem from Section 2. Its proof
via the Ketonen–Pierce construction is outside this file. The file applies
it to the strict monoid after proving countability, commutativity, and
conicality. The coding uses Boolean orders on the natural numbers and
countable finitary relational signatures.
-/
"""


def contents(name):
    s = (root / f"{name}.lean").read_text(encoding="utf-8-sig")
    s = re.sub(r"^import [^\n]+\n", "", s, flags=re.M)
    if name == "RangeClass":
        # ExactRange uses the maximal-ideal predicate alone from this module.
        s = s[:s.index("/-- The class C")] + "\nend FaithfulBorel.RangeClass\n"
    if name == "BlockLabels":
        # The variable-length argument in StrictForward uses these finite products.
        s = s[:s.index("/-- The block numbered")] + s[s.index("def blockOrder "):s.index("private def readWindow ")] + "\nend FaithfulBorel.Collapse\n"
    if name == "StrictPresentation":
        start = s.index("/-!")
        end = s.index("-/", start) + 2
        s = s[:start] + s[end:]
    return s.strip()


def assemble():
    chunks = [header]
    for name in modules:
        if name in headings:
            chunks.append("/-! ## " + headings[name] + " -/")
        chunks.append(contents(name))
    return "\n\n".join(chunks) + "\n"


if __name__ == "__main__":
    (root / "Revised.lean").write_text(assemble(), encoding="utf-8")
