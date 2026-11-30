import Std

namespace FaithfulBorel

/-- A simple undirected graph with vertex set ℕ. -/
structure Graph where
  adj : Nat → Nat → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

structure GraphIso (G H : Graph) where
  toFun : Nat → Nat
  invFun : Nat → Nat
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_adj : ∀ x y, G.adj x y ↔ H.adj (toFun x) (toFun y)

/-- The two sequences of finite induced embeddings in Lemma 4.3.
    Stage functions are recorded on ℕ for convenience. Only their values
    below the indicated cutoff have any significance. -/
structure BackAndForth (G H : Graph) where
  m : Nat → Nat
  n : Nat → Nat
  m_le_n : ∀ k, m k ≤ n k
  n_le_next_m : ∀ k, n k ≤ m (k + 1)
  m_cofinal : ∀ x, ∃ k, x < m k
  forward : Nat → Nat → Nat
  backward : Nat → Nat → Nat
  forward_lt : ∀ k x, x < m k → forward k x < n k
  backward_lt : ∀ k y, y < n k → backward k y < m (k + 1)
  map_adj : ∀ k x y, x < m k → y < m k →
    (G.adj x y ↔ H.adj (forward k x) (forward k y))
  back_after_forward : ∀ k x, x < m k → backward k (forward k x) = x
  forward_after_back : ∀ k y, y < n k → forward (k + 1) (backward k y) = y

private theorem grows {s : Nat → Nat} (step : ∀ k, s k ≤ s (k + 1))
    {i j : Nat} (h : i ≤ j) : s i ≤ s j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (step _)

private theorem agree_later {s : Nat → Nat} {f : Nat → Nat → Nat}
    (grow : ∀ k, s k ≤ s (k + 1))
    (agree : ∀ k x, x < s k → f k x = f (k + 1) x)
    {i j x : Nat} (h : i ≤ j) (hx : x < s i) : f i x = f j x := by
  induction h with
  | refl => rfl
  | step h ih => exact ih.trans (agree _ _ (Nat.lt_of_lt_of_le hx (grows grow h)))

/-- Pick any stage at which the vertex occurs. -/
private noncomputable def assemble {s : Nat → Nat}
    (cofinal : ∀ x, ∃ k, x < s k) (f : Nat → Nat → Nat) (x : Nat) : Nat :=
  f (Classical.choose (cofinal x)) x

private theorem assemble_eq {s : Nat → Nat} (cofinal : ∀ x, ∃ k, x < s k)
    {f : Nat → Nat → Nat} (grow : ∀ k, s k ≤ s (k + 1))
    (agree : ∀ k x, x < s k → f k x = f (k + 1) x)
    (k x : Nat) (hx : x < s k) : assemble cofinal f x = f k x := by
  let i := Classical.choose (cofinal x)
  have hi : x < s i := Classical.choose_spec (cofinal x)
  change f i x = f k x
  rcases Nat.le_total i k with hik | hki
  · exact agree_later grow agree hik hi
  · exact (agree_later grow agree hki hx).symm

/-- Coherent cofinal finite embeddings assemble to a graph isomorphism.
    This is the graph-theoretic last step of Lemma 4.3. -/
noncomputable def iso_of_backAndForth {G H : Graph}
    (z : BackAndForth G H) : GraphIso G H := by
  have mgrow k := Nat.le_trans (z.m_le_n k) (z.n_le_next_m k)
  have ngrow k := Nat.le_trans (z.n_le_next_m k) (z.m_le_n (k + 1))
  have nc : ∀ y, ∃ k, y < z.n k := by
    intro y
    obtain ⟨k, hk⟩ := z.m_cofinal y
    exact ⟨k, Nat.lt_of_lt_of_le hk (z.m_le_n k)⟩
  have fs : ∀ k x, x < z.m k → z.forward k x = z.forward (k + 1) x := by
    intro k x hx
    calc
      z.forward k x = z.forward (k + 1) (z.backward k (z.forward k x)) :=
        (z.forward_after_back k _ (z.forward_lt k x hx)).symm
      _ = z.forward (k + 1) x := congrArg _ (z.back_after_forward k x hx)
  have bs : ∀ k y, y < z.n k → z.backward k y = z.backward (k + 1) y := by
    intro k y hy
    calc
      z.backward k y = z.backward (k + 1) (z.forward (k + 1) (z.backward k y)) :=
        (z.back_after_forward (k + 1) _ (z.backward_lt k y hy)).symm
      _ = z.backward (k + 1) y := congrArg _ (z.forward_after_back k y hy)
  let F := assemble z.m_cofinal z.forward
  let B := assemble nc z.backward
  have hf : ∀ k x, x < z.m k → F x = z.forward k x := assemble_eq z.m_cofinal mgrow fs
  have hb : ∀ k y, y < z.n k → B y = z.backward k y := assemble_eq nc ngrow bs
  refine ⟨F, B, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨k, hk⟩ := z.m_cofinal x
    rw [hf k x hk, hb k _ (z.forward_lt k x hk)]
    exact z.back_after_forward k x hk
  · intro y
    obtain ⟨k, hk⟩ := nc y
    rw [hb k y hk, hf (k + 1) _ (z.backward_lt k y hk)]
    exact z.forward_after_back k y hk
  · intro x y
    obtain ⟨k, hk⟩ := z.m_cofinal (max x y)
    have hx := Nat.lt_of_le_of_lt (Nat.le_max_left x y) hk
    have hy := Nat.lt_of_le_of_lt (Nat.le_max_right x y) hk
    rw [hf k x hx, hf k y hy]
    exact z.map_adj k x y hx hy

end FaithfulBorel
