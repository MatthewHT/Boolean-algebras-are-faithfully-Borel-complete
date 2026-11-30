import StrictCoherence
import StrictForward

namespace FaithfulBorel.StrictCoherence

open StrictPresentation
open Collapse
open StrictForward

def blockIndex (G : FaithfulBorel.Graph) {m n : Nat} (h : m < n) : Presented :=
  label (.ofEmb (inclusion G (Nat.le_of_lt h)) h)

/-- The two sorts of local algebraic splittings supplied by an
interleaved chain of actual prefix units. The fields do not specify any
graph embeddings between the two input graphs. -/
structure AlternatingFactors (R : RigidFamily) (G H : FaithfulBorel.Graph) where
  m : Nat → Nat
  n : Nat → Nat
  positive : ∀ k, 0 < m k
  mn : ∀ k, m k < n k
  nm : ∀ k, n k < m (k+1)
  D : Nat → Order
  E : Nat → Order
  splitForward : ∀ k, Nonempty (Iso (R.algebra (blockIndex H (Nat.lt_trans (positive k) (mn k))))
    (product (R.algebra (blockIndex G (positive k))) (D k)))
  splitBackward : ∀ k, Nonempty (Iso (R.algebra (blockIndex G (positive (k+1))))
    (product (R.algebra (blockIndex H (Nat.lt_trans (positive k) (mn k)))) (E k)))
  pairG : ∀ k, Nonempty (Iso (product (D k) (E k))
    (R.algebra (blockIndex G (Nat.lt_trans (mn k) (nm k)))))
  pairH : ∀ k, Nonempty (Iso (product (E k) (D (k+1)))
    (R.algebra (blockIndex H (Nat.lt_trans (nm k) (mn (k+1))))))

private def extendMap {a b : Nat} {U : StrictPresentation.Graph a} {V : StrictPresentation.Graph b}
    (u : Emb U V) (i : Nat) : Nat :=
  if hi : i < a then (u.map ⟨i,hi⟩).val else 0

private theorem induced_at (G : FaithfulBorel.Graph) {n : Nat} (i j : Fin n) :
    (restriction G n).edge i j ↔ G.adj i.val j.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ _ => exact Iff.rfl

/-- Reflection from the local prefix decompositions. Both composite
identities are obtained by stabilizing in the rigid family. -/
noncomputable def iso_of_alternating_factors (R : RigidFamily) (G H : FaithfulBorel.Graph)
    (T : AlternatingFactors R G H) : GraphIso G H := by
  have hf k := local_remainder R (inclusion G (Nat.zero_le (T.m k))) (inclusion H (Nat.zero_le (T.n k)))
    (T.positive k) (T.mn k) (T.D k) (Classical.choice (T.splitForward k))
  have hb k := local_remainder R (inclusion H (Nat.zero_le (T.n k))) (inclusion G (Nat.zero_le (T.m (k+1))))
    (Nat.lt_trans (T.positive k) (T.mn k)) (T.nm k) (T.E k) (Classical.choice (T.splitBackward k))
  let f := fun k => Classical.choose (hf k)
  let g := fun k => Classical.choose (hb k)
  have leftInv k : (f k).thenEmb (g k) = inclusion G (Nat.le_of_lt (Nat.lt_trans (T.mn k) (T.nm k))) :=
    successive_maps R (f k) (g k) _ (T.mn k) (T.nm k) _ _ (Classical.choice (T.pairG k))
      (Classical.choose_spec (hf k)) (Classical.choose_spec (hb k))
  have rightInv k : (g k).thenEmb (f (k+1)) = inclusion H (Nat.le_of_lt (Nat.lt_trans (T.nm k) (T.mn (k+1)))) :=
    successive_maps R (g k) (f (k+1)) _ (T.nm k) (T.mn (k+1)) _ _ (Classical.choice (T.pairH k))
      (Classical.choose_spec (hb k)) (Classical.choose_spec (hf (k+1)))
  have grow (k : Nat) : k ≤ T.m k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := T.mn k; have := T.nm k; omega
  apply iso_of_backAndForth
  refine { m := T.m, n := T.n, m_le_n := fun k => Nat.le_of_lt (T.mn k),
           n_le_next_m := fun k => Nat.le_of_lt (T.nm k),
           m_cofinal := fun x => ⟨x+1, Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (grow _)⟩,
           forward := fun k => extendMap (f k), backward := fun k => extendMap (g k),
           forward_lt := ?_, backward_lt := ?_, map_adj := ?_,
           back_after_forward := ?_, forward_after_back := ?_ }
  · intro k x hx
    simpa only [extendMap, dif_pos hx] using ((f k).map ⟨x,hx⟩).isLt
  · intro k y hy
    simpa only [extendMap, dif_pos hy] using ((g k).map ⟨y,hy⟩).isLt
  · intro k x y hx hy
    simpa only [induced_at, extendMap, dif_pos hx, dif_pos hy] using
      (f k).induced ⟨x,hx⟩ ⟨y,hy⟩
  · intro k x hx
    simp only [extendMap, dif_pos hx, dif_pos ((f k).map ⟨x,hx⟩).isLt]
    exact congrArg (fun e => (e.map ⟨x,hx⟩).val) (leftInv k)
  · intro k y hy
    simp only [extendMap, dif_pos hy, dif_pos ((g k).map ⟨y,hy⟩).isLt]
    exact congrArg (fun e => (e.map ⟨y,hy⟩).val) (rightInv k)

end FaithfulBorel.StrictCoherence
