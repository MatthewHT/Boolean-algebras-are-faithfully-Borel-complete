import FinitePrefixConverse
import Regroup
import ScottTests
import CofinalPrefixes
import Composition

namespace FaithfulBorel

/-- Lemma 4.4's test, when each prefix label is represented by a fixed
    infinitary sentence in the language of Boolean order. -/
def candidateRange (sentences : Nat → ScottTests.OrderFormula 0)
    (extendsPrefix : Nat → Nat → Prop) : BACode → Prop :=
  RangeClass.candidate (fun a b A => A.le a b) (ScottTests.block sentences) extendsPrefix

theorem candidateRange_borel (sentences : Nat → ScottTests.OrderFormula 0)
    (extendsPrefix : Nat → Nat → Prop) : baSpace.measurable (candidateRange sentences extendsPrefix) :=
  RangeClass.candidate_measurable baSpace _ _ _ measurable_order (ScottTests.block_measurable sentences)

theorem candidateRange_iso (sentences : Nat → ScottTests.OrderFormula 0)
    (extendsPrefix : Nat → Nat → Prop) {A B : BACode} (e : BAIso A B) :
    candidateRange sentences extendsPrefix A ↔ candidateRange sentences extendsPrefix B :=
  RangeClass.candidate_congr _ _ _ e.f (fun b => ⟨e.g b, e.right_inv b⟩)
    e.order_iff (ScottTests.block_iso sentences e)

/-- Open inputs about the proposed coding. The factor table is indexed by
    the stage n and the finite adjacency table on [n+1]. Its intended entries
    are the rigid Ketonen factors. The finite graph labels, extension relation,
    and Scott sentences must be chosen together with this table.

    A value of this structure is needed to apply the closing theorem.
    Its existence is not established in this file. -/
structure Section4Data where
  factors : OnePoint.Factors
  laws : OnePoint.FactorLaws factors
  sentence : Nat → ScottTests.OrderFormula 0
  extendsPrefix : Nat → Nat → Prop
  /-- Lemma 4.2. Split the two sequences of factors through a common
      alternating sequence using isomorphisms of finite block products. -/
  splitBlocks : ∀ {G H}, BackAndForth G H →
    Nonempty (Regroup.CommonRefinement (Regroup.family factors G) (Regroup.family factors H))
  /-- Lemma 4.3. The recovered finite graph embeddings must satisfy both
      composite identities. -/
  recover : ∀ {G H}, BAIso (OnePoint.graphSum factors laws G) (OnePoint.graphSum factors laws H) →
    Nonempty (BackAndForth G H)
  /-- Lemma 4.4, Claim 3, restricted to the actual outputs of the map. -/
  imagePasses : ∀ G, candidateRange sentence extendsPrefix (OnePoint.graphSum factors laws G)
  /-- Lemma 4.4, Claim 2. Identify the relative complements along the cofinal
      prefix chain and realize the resulting algebra as an output. -/
  reconstruct : ∀ A, candidateRange sentence extendsPrefix A →
    RangeClass.PrefixChain A (ScottTests.block sentence) extendsPrefix →
    ∃ G, BAEq (OnePoint.graphSum factors laws G) A

/-- Definition 4.1 gives a faithful Borel reduction once the four structural
    obligations above have been proved for a single choice of factor data. -/
theorem graph_reduction_of_section4 (d : Section4Data) :
    IsFaithfulReduction graphSpace baSpace GraphEq BAEq (OnePoint.graphSum d.factors d.laws) := by
  refine ⟨OnePoint.graphSum_borel _ _, ?_, ?_⟩
  · intro G H
    constructor
    · rintro ⟨i⟩
      obtain ⟨w⟩ := d.splitBlocks (backAndForth_of_iso i)
      exact ⟨w.iso d.laws d.laws⟩
    · rintro ⟨e⟩
      exact (iso_iff_backAndForth G H).mpr (d.recover e)
  · apply baSpace.congr (candidateRange_borel d.sentence d.extendsPrefix)
    intro A
    constructor
    · intro h
      obtain ⟨G, i⟩ := d.reconstruct A h (RangeClass.cofinalPrefixesOfCandidate h)
      exact ⟨G, trivial, i⟩
    · rintro ⟨G, _, ⟨i⟩⟩
      exact (candidateRange_iso _ _ i).mp (d.imagePasses G)

/-- Conditional version of Theorem 1.1. The first two arguments are standard
    descriptive-set-theoretic inputs. The third contains the manuscript-specific
    construction and proof obligations. -/
theorem booleanAlgebras_faithfullyBorelComplete_of_section4
    (graphs : FaithfullyBorelComplete graphSpace GraphEq)
    (separation : ProjectionSeparation) (d : Section4Data) :
    FaithfullyBorelComplete baSpace BAEq :=
  completeness_of_graph_reduction graphs separation (graph_reduction_of_section4 d)

end FaithfulBorel
