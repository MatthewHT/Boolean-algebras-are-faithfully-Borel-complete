import ErrorCollapse
import LiteralPrefix

namespace PositiveExamples

open ZeroLength

/-- Consecutive blocks of d vertices are complete, without edges between blocks. -/
def groups (d : Nat) : FaithfulBorel.Graph where
  adj i j := i / d = j / d ∧ i ≠ j
  symm := fun h => ⟨h.1.symm, Ne.symm h.2⟩
  loopless := fun _ h => h.2 rfl

abbrev triples := groups 3
abbrev pairs := groups 2

theorem not_isomorphic : ¬ FaithfulBorel.GraphEq triples pairs := by
  rintro ⟨e⟩
  have h01 := (e.map_adj 0 1).mp (by unfold triples groups; decide)
  have h12 := (e.map_adj 1 2).mp (by unfold triples groups; decide)
  have h02 := (e.map_adj 0 2).mp (by unfold triples groups; decide)
  change _ / 2 = _ / 2 ∧ _ ≠ _ at h01 h12 h02
  omega

abbrev chunk (G : FaithfulBorel.Graph) (k : Nat) :=
  inc G (show 6*k ≤ 6*(k+1) by omega)

/-- One intermediate takes the first two new vertices. The other replaces
    the second new vertex by the fourth, which belongs to a different clique. -/
private def sample (gap : Bool) (k x : Nat) :=
  if gap = true ∧ x = 6*k+1 then 6*k+3 else x

private def middle (G : FaithfulBorel.Graph) (k : Nat) (gap : Bool) : Graph (6*k+2) where
  edge i j := G.adj (sample gap k i.val) (sample gap k j.val)
  symm := fun _ _ h => G.symm h
  loopless := fun _ => G.loopless _

private def firstLeg (G : FaithfulBorel.Graph) (k : Nat) (gap : Bool) :
    Emb (restrict G (6*k)) (middle G k gap) where
  map i := ⟨i.val, by omega⟩
  injective := fun _ _ h => Fin.ext (congrArg (fun z : Fin (6*k+2) => z.val) h)
  induced i j := by
    have hi : i.val ≠ 6*k+1 := by omega
    have hj : j.val ≠ 6*k+1 := by omega
    simp [restrict, middle, sample, hi, hj]

private def secondLeg (G : FaithfulBorel.Graph) (k : Nat) (gap : Bool) :
    Emb (middle G k gap) (restrict G (6*(k+1))) where
  map i := ⟨sample gap k i.val, by unfold sample; split <;> omega⟩
  injective i j h := by
    have he : sample gap k i.val = sample gap k j.val := congrArg Fin.val h
    apply Fin.ext
    unfold sample at he
    split at he <;> (try split at he) <;> omega
  induced _ _ := Iff.rfl

private theorem emb_ext {n m} {G : Graph n} {H : Graph m} {e f : Emb G H}
    (h : ∀ i, e.map i = f.map i) : e = f := by
  cases e
  cases f
  cases funext h
  rfl

private theorem passes (G : FaithfulBorel.Graph) (k : Nat) (gap : Bool) :
    FactorsThrough (chunk G k) (middle G k gap) := by
  refine ⟨firstLeg G k gap, secondLeg G k gap, emb_ext (fun i => Fin.ext ?_)⟩
  change sample gap k i.val = i.val
  have hi : i.val ≠ 6*k+1 := by omega
  simp [sample, hi]

private theorem has_neighbor (d k : Nat) (hd : d = 2 ∨ d = 3) (i : Fin (6*k+2)) :
    ∃ j, (middle (groups d) k false).edge i j := by
  have existPartner : ∃ y, y < 6*k+2 ∧ i.val / d = y / d ∧ i.val ≠ y := by
    by_cases hz : i.val % d = 0
    · refine ⟨i.val+1, ?_⟩
      rcases hd with rfl | rfl <;> omega
    · refine ⟨i.val-1, ?_⟩
      rcases hd with rfl | rfl <;> omega
  obtain ⟨y, hy, hq, hn⟩ := existPartner
  exact ⟨⟨y,hy⟩, by simpa [middle, groups, sample] using And.intro hq hn⟩

private theorem gap_isolated (d k : Nat) (hd : d = 2 ∨ d = 3) :
    ∃ i, ∀ j, ¬ (middle (groups d) k true).edge i j := by
  refine ⟨⟨6*k+1, by omega⟩, ?_⟩
  intro j he
  change sample true k (6*k+1) / d = sample true k j.val / d ∧
    sample true k (6*k+1) ≠ sample true k j.val at he
  by_cases hj : j.val = 6*k+1
  · simp [sample, hj] at he
  · simp [sample, hj] at he
    rcases hd with rfl | rfl <;> omega

private theorem middles_differ (d k : Nat) (hd : d = 2 ∨ d = 3) :
    ¬ GraphIsoAt (middle (groups d) k false) (middle (groups d) k true) := by
  rintro ⟨e, onto⟩
  obtain ⟨b,hb⟩ := gap_isolated d k hd
  obtain ⟨i, hi⟩ := onto b
  obtain ⟨j,hj⟩ := has_neighbor d k hd i
  exact hb _ (hi ▸ (e.induced i j).mp hj)

private theorem endpoint_different (d k : Nat) (hd : d = 2 ∨ d = 3) :
    ¬ GraphIsoAt (restrict (groups d) (6*(k+1))) (emptyGraph (6*(k+1))) := by
  rintro ⟨e, _⟩
  let x : Fin (6*(k+1)) := ⟨0, by omega⟩
  let y : Fin (6*(k+1)) := ⟨1, by omega⟩
  have edge : (restrict (groups d) (6*(k+1))).edge x y := by
    change 0 / d = 1 / d ∧ (0 : Nat) ≠ 1
    rcases hd with rfl | rfl <;> decide
  exact (e.induced x y).mp edge

/-- Every six-stage chunk of each example collapses to the same error label. -/
theorem chunk_label {M : Type} [Add M] (C : MismatchCode M)
    (comm : ∀ x y : M, x + y = y + x) (assoc : ∀ x y z : M, (x+y)+z=x+(y+z))
    (d k : Nat) (hd : d = 2 ∨ d = 3) :
    C.label (chunk (groups d) k) = C.err 6 := by
  have h := label_eq_error_of_two_factorizations C comm assoc (chunk (groups d) k)
    _ _ _ (passes _ _ false) (passes _ _ true) (middles_differ d k hd) (endpoint_different d k hd)
  simpa only [show 6*(k+1)-6*k = 6 by omega] using h

end PositiveExamples
