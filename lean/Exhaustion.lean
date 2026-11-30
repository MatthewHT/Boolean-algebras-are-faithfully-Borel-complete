import RelativePieces
import RangeClass

namespace FaithfulBorel.Exhaustion
open RelativePieces StrictPrincipal

noncomputable def top (A : BACode) : Nat :=
  Classical.choose (Classical.choose_spec A.boolean.bounds_complements)

theorem le_top (A : BACode) (x : Nat) : A.le x (top A) :=
  (Classical.choose_spec (Classical.choose_spec A.boolean.bounds_complements)).2.1 x

private theorem complement_exists (A : BACode) (x : Nat) : ∃ y, Piece A x y (top A) := by
  obtain ⟨y, hm, hj⟩ := (Classical.choose_spec (Classical.choose_spec A.boolean.bounds_complements)).2.2 x
  exact ⟨y,hj, fun t hx hy => (hm t).mpr ⟨hx,hy⟩⟩

noncomputable def neg (A : BACode) (x : Nat) := Classical.choose (complement_exists A x)
theorem neg_spec (A : BACode) (x : Nat) : Piece A x (neg A x) (top A) :=
  Classical.choose_spec (complement_exists A x)

/-- The maximal-ideal test implies that one side of every complementary
    pair lies in the ideal. -/
theorem ideal_or_neg {A : BACode} (I : Nat → Prop)
    (maximal : RangeClass.maximalIdeal (fun a b (B : BACode) => B.le a b) (fun a _ => I a) A)
    (x : Nat) : I x ∨ I (neg A x) := by
  by_cases hx : I x
  · exact Or.inl hx
  obtain ⟨p,hp,h⟩ := maximal.2.2.2.2 x hx
  have hj : IsJoin A.le x p (top A) := fun t => ⟨fun ht =>
    ⟨A.boolean.trans _ _ _ (le_top A _) ht, A.boolean.trans _ _ _ (le_top A _) ht⟩,
    fun ⟨h₁,h₂⟩ => h t h₁ h₂ _⟩
  exact Or.inr (maximal.2.1 _ _ hp (le_from_join hj (le_top A _) (neg_spec A x).comm.disjoint))

/-- P starts at zero. The n-th coordinate is the difference between
    P(n+1) and P(n). Nonzero coordinates ensure uniqueness at infinity. -/
structure Decomposition (A : BACode) where
  P : Nat → Nat
  coord : Nat → Nat
  start : P 0 = zero A
  split : ∀ n, Piece A (P n) (coord n) (P (n+1))
  nonzero : ∀ n, coord n ≠ zero A
  covers : ∀ x, ∃ n, A.le x (P n) ∨ A.le (neg A x) (P n)

namespace Decomposition
variable {A : BACode} (C : Decomposition A)

theorem mono {i j} (h : i ≤ j) : A.le (C.P i) (C.P j) := by
  induction h with
  | refl => exact A.boolean.refl _
  | step _ ih => exact A.boolean.trans _ _ _ ih (C.split _).lowers.1

theorem early {i j} (h : i < j) : A.le (C.coord i) (C.P j) :=
  A.boolean.trans _ _ _ (C.split i).lowers.2 (C.mono h)

theorem left_disjoint {x n} (hx : A.le x (C.P n)) : meet A x (C.coord n) = zero A := by
  have h := meet_le A x (C.coord n)
  exact A.boolean.antisymm _ _ ((C.split n).2 _ (A.boolean.trans _ _ _ h.1 hx) h.2) (zero_le ..)

theorem late {i j} (h : i ≤ j) : A.le (C.coord j) (neg A (C.P i)) :=
  le_from_join (neg_spec A _).1 (le_top A _)
    ((meet_comm A _ _).trans (C.left_disjoint (C.mono h)))

theorem zero_tail {x N} (hx : A.le x (C.P N)) {i} (hi : N ≤ i) :
    meet A x (C.coord i) = zero A := C.left_disjoint (A.boolean.trans _ _ _ hx (C.mono hi))

theorem one_tail {x N} (hx : A.le (neg A x) (C.P N)) {i} (hi : N ≤ i) :
    meet A x (C.coord i) = C.coord i := by
  have bound : A.le (C.coord i) x :=
    le_from_join (neg_spec A x).comm.1 (le_top A _) ((meet_comm A _ _).trans (C.zero_tail hx hi))
  exact (meet_comm A _ _).trans (meet_of_le A bound)

theorem coordinate_dense {x : Nat} (vanish : ∀ i, meet A x (C.coord i) = zero A) : x = zero A := by
  have hp (n : Nat) : meet A x (C.P n) = zero A := by
    induction n with
    | zero => rw [C.start, meet_comm, meet_of_le A (zero_le A _)]
    | succ n ih =>
      rw [← join_eq A (C.split n).1, dist, ih, vanish, join_zero_zero]
  obtain ⟨N,h | h⟩ := C.covers x
  · exact (meet_of_le A h).symm.trans (hp N)
  · exact False.elim (C.nonzero N ((C.one_tail h (Nat.le_refl _)).symm.trans (vanish N)))

theorem coordinate_order (x y : Nat) : A.le x y ↔
    ∀ n, A.le (meet A x (C.coord n)) (meet A y (C.coord n)) := by
  refine ⟨fun h n => meet_mono A h (A.boolean.refl _), fun h => ?_⟩
  have zeroDiff : meet A x (neg A y) = zero A := by
    apply C.coordinate_dense
    intro i
    let t := meet A (meet A x (neg A y)) (C.coord i)
    have bounds := meet_le A (meet A x (neg A y)) (C.coord i)
    have tx := A.boolean.trans _ _ _ bounds.1 (meet_le A x (neg A y)).1
    have tn := A.boolean.trans _ _ _ bounds.1 (meet_le A x (neg A y)).2
    have ty := A.boolean.trans _ _ _ (A.boolean.trans _ _ _
      ((mi A x _ _).mpr ⟨tx,bounds.2⟩) (h i)) (meet_le A y _).1
    exact A.boolean.antisymm _ _ ((neg_spec A y).2 t ty tn) (zero_le A _)
  exact le_from_join (neg_spec A y).comm.1 (le_top A _) zeroDiff

private noncomputable def finiteJoin (A : BACode) (v : Nat → Nat) : Nat → Nat
  | 0 => zero A
  | n+1 => join A (finiteJoin A v n) (v n)

private theorem different_coord {v : Nat → Nat} (hv : ∀ i, A.le (v i) (C.coord i))
    {i j} (hne : i ≠ j) : meet A (C.coord i) (v j) = zero A := by
  have m := meet_le A (C.coord i) (v j)
  have mj := A.boolean.trans _ _ _ m.2 (hv j)
  apply A.boolean.antisymm _ _ _ (zero_le A _)
  rcases Nat.lt_or_gt_of_ne hne with small | big
  · exact (C.split j).2 _ (A.boolean.trans _ _ _ m.1 (C.early small)) mj
  · exact (C.split i).2 _ (A.boolean.trans _ _ _ mj (C.early big)) m.1

private theorem read_finite_join {v : Nat → Nat} (hv : ∀ i, A.le (v i) (C.coord i))
    (n i : Nat) : meet A (C.coord i) (finiteJoin A v n) = if i<n then v i else zero A := by
  induction n with
  | zero => simp only [finiteJoin, Nat.not_lt_zero, if_false, meet_comm A (C.coord i),
      meet_of_le A (zero_le A _)]
  | succ n ih =>
    rw [finiteJoin, dist, ih]
    by_cases eq : i = n
    · subst i
      rw [if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _), meet_comm,
        meet_of_le A (hv _), join_of_le A (zero_le A _)]
    · rw [C.different_coord hv eq, join_of_ge A (zero_le A _)]
      by_cases h : i < n <;> simp [h, show (i<n+1) ↔ i<n by omega]

/-- An eventually-bottom or eventually-top sequence of values in the
    component algebras has an antecedent. For a top tail, add the complement
    of the last finite prefix to the finite join of the specified coordinates. -/
theorem realize {v : Nat → Nat} (hv : ∀ i, A.le (v i) (C.coord i))
    (tail : ∃ N, (∀ i, N≤i → v i = zero A) ∨ (∀ i, N≤i → v i = C.coord i)) :
    ∃ x, ∀ i, meet A x (C.coord i) = v i := by
  obtain ⟨N,h | h⟩ := tail
  · refine ⟨finiteJoin A v N, fun i => ?_⟩
    rw [meet_comm, C.read_finite_join hv]
    split <;> first | rfl | exact (h i (by omega)).symm
  · refine ⟨join A (finiteJoin A v N) (neg A (C.P N)), fun i => ?_⟩
    rw [meet_comm, dist, C.read_finite_join hv]
    by_cases small : i < N
    · rw [if_pos small]
      have eq : meet A (C.coord i) (neg A (C.P N)) = zero A := by
        have m := meet_le A (C.coord i) (neg A (C.P N))
        exact A.boolean.antisymm _ _ ((neg_spec A _).2 _ (A.boolean.trans _ _ _ m.1 (C.early small)) m.2)
          (zero_le A _)
      rw [eq, join_of_ge A (zero_le A _)]
    · have le : N ≤ i := Nat.le_of_not_lt small
      rw [if_neg small, meet_of_le A (C.late le), join_of_le A (zero_le A _), h i le]

end Decomposition
end FaithfulBorel.Exhaustion
