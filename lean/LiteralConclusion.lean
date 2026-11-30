import PositiveExamples
import BlockLabels

namespace FaithfulBorel.LiteralCoding
open ZeroLength OnePoint Collapse

private def intervalLabel {M : Type} [Add M] (C : MismatchCode M)
    (G : FaithfulBorel.Graph) (a b : Nat) : M :=
  if h : a ≤ b then C.label (inc G h) else C.err 0

/-- Finite induction on a nonempty interval. Its stage labels sum to the
    label of the single induced inclusion over the entire interval. -/
theorem blockLabel_eq_inclusion {M : Type} [Add M] (C : MismatchCode M)
    (G : FaithfulBorel.Graph) (a : Nat) (k : Nat) :
    blockLabel (stepLabel C G) a k = C.label (inc G (show a ≤ a + k + 1 by omega)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change blockLabel (stepLabel C G) a k + C.label (inc G (Nat.le_succ (a+k+1))) = _
    rw [ih]
    exact (C.compose _ _).symm

private theorem six_steps {M : Type} [Add M] (C : MismatchCode M)
    (comm : ∀ x y : M, x+y=y+x) (assoc : ∀ x y z : M, (x+y)+z=x+(y+z))
    (d b : Nat) (hd : d=2 ∨ d=3) :
    blockLabel (stepLabel C (PositiveExamples.groups d)) (b*(5+1)) 5 = C.err 6 := by
  let G := PositiveExamples.groups d
  have toInterval : ∀ a, blockLabel (stepLabel C G) a 5 = intervalLabel C G a (a+5+1) := by
    intro a
    simpa only [intervalLabel, dif_pos (show a ≤ a+5+1 by omega)] using blockLabel_eq_inclusion C G a 5
  rw [toInterval, show b*(5+1) = 6*b by omega, show 6*b+5+1 = 6*(b+1) by omega]
  simpa only [intervalLabel, dif_pos (show 6*b ≤ 6*(b+1) by omega)] using
    PositiveExamples.chunk_label C comm assoc d b hd

/-- The literal Section 3 rules identify the output algebras of two
    nonisomorphic graphs. `C` need only respect composition at identical
    middle objects and the mismatch rule at nonisomorphic middle objects.
    `plus` is the direct-product law of the Boolean factor realization.
    `stage` identifies the normalized one-point-sum coordinates with the
    Boolean factors specified by the one-step embedding labels.

    The witnesses are countably many disjoint triangles and countably many
    disjoint edges. The proof groups both one-point sums six factors at a time. -/
theorem literal_coding_counterexample {M : Type} [Add M] (C : MismatchCode M)
    (comm : ∀ x y : M, x+y=y+x) (assoc : ∀ x y z : M, (x+y)+z=x+(y+z))
    (B : M → Collapse.Order)
    (plus : ∀ x y, Collapse.Iso (Collapse.product (B x) (B y)) (B (x+y)))
    (F : Factors) (L : FactorLaws F)
    (stage : ∀ G n, Collapse.Iso (factorOrder (Regroup.family F G) n) (B (stepLabel C G n))) :
    ¬ GraphEq PositiveExamples.triples PositiveExamples.pairs ∧
    BAEq (graphSum F L PositiveExamples.triples) (graphSum F L PositiveExamples.pairs) := by
  refine ⟨PositiveExamples.not_isomorphic, ⟨graphSum_iso_of_block_labels B plus L L _ _ _ _
    (stage PositiveExamples.triples) (stage PositiveExamples.pairs) 5 ?_⟩⟩
  intro b
  exact (six_steps C comm assoc 3 b (Or.inr rfl)).trans (six_steps C comm assoc 2 b (Or.inl rfl)).symm

end FaithfulBorel.LiteralCoding
