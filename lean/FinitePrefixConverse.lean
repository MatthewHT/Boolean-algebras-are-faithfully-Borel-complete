import BackAndForth

namespace FaithfulBorel

/-- An exclusive upper bound for all images of the first n vertices. -/
private def imageBound (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (imageBound f n) (f n + 1)

private theorem lt_imageBound (f : Nat → Nat) (x n : Nat) :
    x < n → f x < imageBound f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro hx
    change f x < max (imageBound f n) (f n + 1)
    by_cases h : x < n
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_left _ _)
    · have e : x = n := by omega
      subst x
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)

/-- The cutoffs in Lemma 4.2 can be chosen strictly increasing.
    Each target prefix contains the previous prefix's image under the
    isomorphism or its inverse. -/
def backAndForth_of_iso {G H : Graph} (e : GraphIso G H) : BackAndForth G H := by
  let nextN := fun m => max (m + 1) (imageBound e.toFun m)
  let nextM := fun n => max (n + 1) (imageBound e.invFun n)
  let m : Nat → Nat := Nat.rec 0 (fun _ mk => nextM (nextN mk))
  let n := fun k => nextN (m k)
  have mn (k : Nat) : m k + 1 ≤ n k := Nat.le_max_left _ _
  have nm (k : Nat) : n k + 1 ≤ m (k + 1) := Nat.le_max_left _ _
  have hk (k : Nat) : k ≤ m k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.le_trans (Nat.succ_le_succ ih)
        (Nat.le_trans (mn k) (Nat.le_trans (Nat.le_succ _) (nm k)))
  refine {
    m := m, n := n
    m_le_n := fun k => Nat.le_trans (Nat.le_succ _) (mn k)
    n_le_next_m := fun k => Nat.le_trans (Nat.le_succ _) (nm k)
    m_cofinal := fun x => ⟨x + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (hk _)⟩
    forward := fun _ => e.toFun
    backward := fun _ => e.invFun
    forward_lt := ?_, backward_lt := ?_
    map_adj := fun _ x y _ _ => e.map_adj x y
    back_after_forward := fun _ x _ => e.left_inv x
    forward_after_back := fun _ y _ => e.right_inv y }
  · intro k x hx
    exact Nat.lt_of_lt_of_le (lt_imageBound _ _ _ hx) (Nat.le_max_right _ _)
  · intro k y hy
    exact Nat.lt_of_lt_of_le (lt_imageBound _ _ _ hy) (Nat.le_max_right _ _)

theorem iso_iff_backAndForth (G H : Graph) :
    Nonempty (GraphIso G H) ↔ Nonempty (BackAndForth G H) :=
  ⟨fun ⟨e⟩ => ⟨backAndForth_of_iso e⟩, fun ⟨z⟩ => ⟨iso_of_backAndForth z⟩⟩

end FaithfulBorel
