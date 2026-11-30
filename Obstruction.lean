import Std

/-!
# A check on the back-and-forth step of Lemma 4.3

In each direction there can be induced embeddings of every initial segment
into the next initial segment of the other graph, even when the two graphs
are nonisomorphic. The example is a perfect matching and a perfect matching
with one additional isolated vertex. No Boolean-algebra isomorphism is
asserted by this example.
-/

namespace PrefixCounterexample

abbrev EdgeRelation := Nat → Nat → Prop

/-- The two vertices numbered `2k` and `2k+1` form the `k`th edge. -/
def matching (i j : Nat) : Prop := i / 2 = j / 2 ∧ i ≠ j

/-- Add the isolated vertex zero and shift the matching up by one. -/
def withIsolated : EdgeRelation
  | i + 1, j + 1 => matching i j
  | _, _ => False

def Simple (E : EdgeRelation) : Prop :=
  (∀ x, ¬ E x x) ∧ (∀ x y, E x y → E y x)

theorem matching_simple : Simple matching := by
  exact ⟨fun _ h => h.2 rfl, fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩

theorem withIsolated_simple : Simple withIsolated := by
  constructor
  · intro x
    cases x with
    | zero => exact id
    | succ n => exact matching_simple.1 n
  · intro x y h
    cases x <;> cases y <;> first | exact False.elim h | exact matching_simple.2 _ _ h

def PrefixEmbeds (E F : EdgeRelation) (m n : Nat) : Prop :=
  ∃ f : Fin m → Fin n,
    (∀ x y, f x = f y → x = y) ∧
    ∀ x y, E x.val y.val ↔ F (f x).val (f y).val

def Isomorphic (E F : EdgeRelation) : Prop :=
  ∃ f : Nat → Nat,
    (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y) ∧
    ∀ x y, E x y ↔ F (f x) (f y)

private def backward : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

private theorem backward_embedding (i j : Nat) :
    withIsolated i j ↔ matching (backward i) (backward j) := by
  cases i <;> cases j <;> simp [withIsolated, backward, matching] <;> omega

private theorem backward_injective (i j : Nat) (h : backward i = backward j) :
    i = j := by
  cases i <;> cases j <;> simp_all [backward]

theorem forward_prefix (n : Nat) : PrefixEmbeds matching withIsolated n (n + 1) := by
  refine ⟨fun x => ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩, ?_, fun _ _ => Iff.rfl⟩
  intro x y h
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))

theorem backward_prefix (n : Nat) : PrefixEmbeds withIsolated matching n (n + 1) := by
  have bound (x : Fin n) : backward x.val < n + 1 := by
    have lt := x.isLt
    cases h : x.val <;> simp [backward] <;> omega
  refine ⟨fun x => ⟨backward x.val, bound x⟩, ?_, fun x y => backward_embedding x.val y.val⟩
  intro x y h
  exact Fin.ext (backward_injective x.val y.val (congrArg Fin.val h))

private theorem has_partner (i : Nat) : ∃ j, matching i j := by
  by_cases even : i % 2 = 0
  · exact ⟨i + 1, by unfold matching; omega⟩
  · exact ⟨i - 1, by unfold matching; omega⟩

theorem not_isomorphic : ¬ Isomorphic matching withIsolated := by
  rintro ⟨f, _, onto, edges⟩
  obtain ⟨i, hi⟩ := onto 0
  obtain ⟨j, hj⟩ := has_partner i
  have h := (edges i j).mp hj
  rw [hi] at h
  exact h

/-- In particular, one can alternate the cuts `0,1,2,3,…` in Lemma 4.3.
Compatibility of successive maps needs a separate argument. -/
theorem alternating_prefixes_do_not_suffice :
    (∀ n, PrefixEmbeds matching withIsolated n (n + 1)) ∧
    (∀ n, PrefixEmbeds withIsolated matching n (n + 1)) ∧
    ¬ Isomorphic matching withIsolated :=
  ⟨forward_prefix, backward_prefix, not_isomorphic⟩

end PrefixCounterexample
