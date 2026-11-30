import StrictLimitSum
import ExactRange
import ExhaustionStream

namespace FaithfulBorel.StrictReconstruct

open StrictPresentation
open OnePoint Regroup StrictForward StrictPrincipal Collapse

/-- Recover finite graph stages with their *given* labeled arrows. -/
noncomputable def graphChain {S A} (c : ExactRange.Chain S A) : StrictLimit.Chain where
  size j := (c.stage j).size
  grow j := Classical.choose (Classical.choose_spec (c.typed_transition j))
  positive j := (c.stage j).pos
  graph j := (c.stage j).graph
  arrow j := Classical.choose (c.typed_transition j)

private theorem empty_arrow {F H : StrictPresentation.Graph 0} {n : Nat}
    {G : StrictPresentation.Graph n} (f : Emb F G) (g : Emb H G) (hn : 0<n) :
    Arrow.ofEmb f hn = Arrow.ofEmb g hn := by
  have hFG : F = H := by
    have edge : F.edge = H.edge := funext (fun i => Fin.elim0 i)
    cases F
    cases H
    cases edge
    rfl
  subst H
  have maps : f.map = g.map := funext (fun i => Fin.elim0 i)
  cases f
  cases g
  cases maps
  rfl

private theorem initial_arrow {S A} (c : ExactRange.Chain S A) :
    (graphChain c).stepArrow 0 = (c.stage 0).prefixArrow := empty_arrow _ _ _

private theorem later_arrow {S A} (c : ExactRange.Chain S A) (j : Nat) :
    (graphChain c).stepArrow (j+1) = c.arrow j :=
  Classical.choose_spec (Classical.choose_spec (c.typed_transition j))

private noncomputable def prefixUnit {S A} (c : ExactRange.Chain S A) : Nat → Nat
  | 0 => zero A
  | j+1 => c.top j

private def coordinate {S A} (c : ExactRange.Chain S A) : Nat → Nat
  | 0 => c.top 0
  | j+1 => c.part j

private theorem coordinateBlock {S A} (c : ExactRange.Chain S A) (j : Nat) :
    ExactRange.block S ((graphChain c).stepArrow j) (coordinate c j) A := by
  cases j with
  | zero => rw [initial_arrow]; exact c.hasPrefix 0
  | succ j => rw [later_arrow]; exact c.hasFactor j

private def normalized {F : Factors} (D : FactorData presentedLabels F) (C : StrictLimit.Chain) :
    Family where
  carrier j := (D.arrow (C.stepArrow j)).carrier
  le j := (D.arrow (C.stepArrow j)).le
  zero j := (D.arrow (C.stepArrow j)).zero
  one j := (D.arrow (C.stepArrow j)).one

private theorem nonzero_coordinate {A : BACode} {x : Nat} {B : Family} {j : Nat}
    (e : Iso (principal A x) (factorOrder B j)) : x ≠ zero A := by
  intro z
  have same : (principal A x).top = (principal A x).bot := Subtype.ext z
  have bad : (factorOrder B j).top = (factorOrder B j).bot :=
    e.top.symm.trans ((congrArg e.toFun same).trans e.bot)
  exact (by decide : (1:Nat) ≠ 0) (congrArg Subtype.val bad)

private noncomputable def decomposition {S A} (c : ExactRange.Chain S A)
    (hmax : RangeClass.maximalIdeal (fun a b (B : BACode) => B.le a b) (ExactRange.ideal S) A)
    (hn : ∀ j, coordinate c j ≠ zero A) : Exhaustion.Decomposition A where
  P := prefixUnit c
  coord := coordinate c
  start := rfl
  nonzero := hn
  split j := by
    cases j with
    | zero =>
      exact ⟨fun t => ⟨fun h => ⟨zero_le A _,h⟩,fun h => h.2⟩, fun _ h _ => h⟩
    | succ j =>
      exact ⟨(c.isDifference j).1, fun i a b => (c.isDifference j).2 i a b _⟩
  covers x := by
    rcases Exhaustion.ideal_or_neg (fun z => ExactRange.ideal S z A) hmax x with h | h
    · obtain ⟨j,hj⟩ := (c.cofinal _).mp h
      exact ⟨j+1, Or.inl hj⟩
    · obtain ⟨j,hj⟩ := (c.cofinal _).mp h
      exact ⟨j+1, Or.inr hj⟩

/-- Every algebra passing the exact range criterion is isomorphic to the
one-point sum of the graph obtained as its labeled direct limit. -/
theorem candidate_to_satRange {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) (S : ExactRange.Sentences) (A : BACode)
    (spec : ∀ u x, ExactRange.block S u x A ↔
      Nonempty (Iso (principal A x) (D.algebra (label u))))
    (add : ExactRange.LocalAdditivity S A) (h : ExactRange.candidate S A) :
    SatImage BAEq (graphSum F L) (fun _ => True) A := by
  let c := ExactRange.chainOfCandidate h add
  let C := graphChain c
  let X := normalized D C
  have realized (j : Nat) : Iso (factorOrder X j) (D.algebra (label (C.stepArrow j))) :=
    D.identified (C.stepArrow j)
  let principalIso' (j : Nat) : Iso (principal A (coordinate c j)) (factorOrder X j) :=
    (Classical.choice ((spec _ _).mp (coordinateBlock c j))).trans (realized j).symm
  let exhaustion := decomposition c h.1 (fun j => nonzero_coordinate (principalIso' j))
  let p : Presentation A X := exhaustion.presentation X principalIso'
  have ref := StrictLimit.chainRefinement D C X realized
  exact ⟨C.limit, trivial, ⟨(p.isoOfRefinement L ref).symm⟩⟩

end FaithfulBorel.StrictReconstruct
