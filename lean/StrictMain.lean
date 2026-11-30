import ExactImage
import StrictReconstruct
import RealizationTable
import Composition

namespace FaithfulBorel
open OnePoint StrictForward StrictPrincipal RealizationTable Collapse

/-- Scott's isomorphism theorem, specialized to countable Boolean order
    presentations (finite presentations are allowed). -/
def ScottPrinciple : Prop :=
  ∀ N : NormalFactor, FactorOps N.carrier N.le → ∃ φ : ScottTests.OrderFormula 0,
    ∀ (A : BACode) (x : Nat), ScottTests.eval φ A x Fin.elim0 ↔
      Nonempty (Iso (principal A x) N.order)

private theorem get_tests (scott : ScottPrinciple) (R : RigidRealization) :
    ∃ S : ExactRange.Sentences, ExactImage.ScottSpec (data R) S := by
  let chooseTest (f : StrictPresentation.Arrow) := scott (R.arrow f) (R.ops f)
  refine ⟨fun f => Classical.choose (chooseTest f), ?_⟩
  intro f x A
  apply (Classical.choose_spec (chooseTest f) A x).trans
  exact ⟨fun ⟨i⟩ => ⟨i.trans (R.identifies f)⟩, fun ⟨i⟩ => ⟨i.trans (R.identifies f).symm⟩⟩

theorem exact_range_iff {F : Factors} (D : FactorData presentedLabels F) (L : FactorLaws F)
    (rigid : StrictLadder.Realization D) {S : ExactRange.Sentences} (types : ExactImage.ScottSpec D S)
    (A : BACode) :
    ExactRange.candidate S A ↔ SatImage BAEq (graphSum F L) (fun _ => True) A := by
  constructor
  · exact StrictReconstruct.candidate_to_satRange D L S A (fun u x => types u x A)
      (ExactImage.localAdditivity D types A)
  · rintro ⟨G,_,⟨e⟩⟩
    exact (ExactRange.candidate_iso S e).mp (ExactImage.candidate_of_graphSum D L rigid types G)

/-- Section 4. The graph map is explicitly the one-point sum. Its two
    isomorphism implications and its Borel saturated range are conclusions. -/
theorem graph_reduction_of_rigid_realization (R : RigidRealization) (scott : ScottPrinciple) :
    IsFaithfulReduction graphSpace baSpace GraphEq BAEq (graphSum (table R) (laws R)) := by
  let D := data R
  let L := laws R
  let real : StrictLadder.Realization D := ⟨R.reflect,R.remainder⟩
  obtain ⟨S,hs⟩ := get_tests scott R
  refine ⟨graphSum_borel _ _, ?_, ?_⟩
  · intro G H
    exact ⟨fun ⟨e⟩ => ⟨graphSumIso D L e⟩, fun ⟨e⟩ => ⟨StrictLadder.strict_reflect D L real e⟩⟩
  · exact baSpace.congr (ExactRange.candidate_measurable S) (exact_range_iff D L real hs)

/-- Theorem 1.1 relative to the rigid realization of Section 2 and the
    explicitly indicated background results in descriptive set theory. -/
theorem booleanAlgebras_faithfullyBorelComplete_of_rigidKetonen
    (ketonen : Nonempty RigidRealization) (scott : ScottPrinciple)
    (graphs : FaithfullyBorelComplete graphSpace GraphEq) (separation : ProjectionSeparation) :
    FaithfullyBorelComplete baSpace BAEq := by
  obtain ⟨R⟩ := ketonen
  exact completeness_of_graph_reduction graphs separation (graph_reduction_of_rigid_realization R scott)

end FaithfulBorel
