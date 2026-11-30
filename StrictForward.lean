import BlockLabels
import FinitePrefixConverse
import StrictPresentation

namespace FaithfulBorel.StrictForward

open Collapse Regroup OnePoint

/-- Strictly increasing cutoffs starting at zero partition all stages into
nonempty finite intervals. -/
structure Cuts where
  atN : Nat → Nat
  zero : atN 0 = 0
  strict : ∀ b, atN b < atN (b+1)

private theorem mono_of_step {d : Nat → Nat} (h : ∀ b, d b ≤ d (b+1))
    {i j : Nat} (hij : i ≤ j) : d i ≤ d j := by
  induction hij with
  | refl => omega
  | step _ ih => exact Nat.le_trans ih (h _)

private def owner (c : Cuts) : Nat → Nat
  | 0 => 0
  | n+1 => let b := owner c n
           if c.atN (b+1) ≤ n+1 then b+1 else b

private theorem owner_bounds (c : Cuts) (i : Nat) :
    c.atN (owner c i) ≤ i ∧ i < c.atN (owner c i+1) := by
  induction i with
  | zero =>
      change c.atN 0 ≤ 0 ∧ 0 < c.atN 1
      exact ⟨Nat.le_of_eq c.zero, c.zero ▸ c.strict 0⟩
  | succ i ih =>
      change c.atN (if c.atN (owner c i+1) ≤ i+1 then owner c i+1 else owner c i) ≤ i+1 ∧ _
      by_cases h : c.atN (owner c i+1) ≤ i+1
      · simp only [owner, if_pos h]
        have := c.strict (owner c i+1)
        omega
      · simp only [owner, if_neg h]
        omega

private theorem owner_eq (c : Cuts) (b i : Nat) (lo : c.atN b ≤ i) (hi : i < c.atN (b+1)) :
    owner c i = b := by
  have hw := owner_bounds c i
  have mon := @mono_of_step c.atN (fun j => Nat.le_of_lt (c.strict j))
  rcases Nat.lt_trichotomy (owner c i) b with h | e | h
  · have := mon (i := owner c i + 1) (j := b) h
    omega
  · exact e
  · have := mon (i := b + 1) (j := owner c i) h
    omega

def Cuts.partition (c : Cuts) : Partition where
  block := owner c
  mono := mono_of_step (fun i => by
    change owner c i ≤ if c.atN (owner c i+1) ≤ i+1 then owner c i+1 else owner c i
    split <;> omega)
  onto b := ⟨c.atN b, owner_eq c b _ (Nat.le_refl _) (c.strict b)⟩

def Cuts.predLength (c : Cuts) (b : Nat) := c.atN (b+1) - c.atN b - 1

theorem Cuts.stop (c : Cuts) (b : Nat) :
    c.atN b + c.predLength b + 1 = c.atN (b+1) := by
  have := c.strict b
  unfold Cuts.predLength
  omega

private def cutSlot (c : Cuts) (b : Nat) (i : Fin (c.predLength b+1)) : Slot c.partition b :=
  ⟨c.atN b+i.val, owner_eq c b _ (by omega) (by have := c.stop b; omega)⟩

private theorem cut_bounds (c : Cuts) {b} (i : Slot c.partition b) :
    c.atN b ≤ i.val ∧ i.val < c.atN (b+1) := by
  obtain ⟨i,h⟩ := i
  change owner c i = b at h
  subst b
  exact owner_bounds c i

private def cutOffset (c : Cuts) {b} (i : Slot c.partition b) : Fin (c.predLength b+1) :=
  ⟨i.val - c.atN b, by have := cut_bounds c i; have := c.stop b; omega⟩

private theorem cutSlot_cutOffset (c : Cuts) {b} (i : Slot c.partition b) :
    cutSlot c b (cutOffset c i) = i := Subtype.ext (Nat.add_sub_of_le (cut_bounds c i).1)

private theorem cutOffset_cutSlot (c : Cuts) {b} (i : Fin (c.predLength b+1)) :
    cutOffset c (cutSlot c b i) = i := Fin.ext (Nat.add_sub_cancel_left _ _)

private def cutWindow (A : Family) (c : Cuts) (b : Nat) :
    Iso (blockOrder A c.partition b) (window A (c.atN b) (c.predLength b)) where
  toFun u i := u (cutSlot c b i)
  invFun v j := ⟨(v (cutOffset c j)).val, by
    have he : c.atN b+(cutOffset c j).val = j.val := congrArg Subtype.val (cutSlot_cutOffset c j)
    exact he ▸ (v (cutOffset c j)).property⟩
  left u := by
    funext j
    apply Subtype.ext
    change (u (cutSlot c b (cutOffset c j))).val = (u j).val
    rw [cutSlot_cutOffset]
  right v := by
    funext j
    apply Subtype.ext
    change (v (cutOffset c (cutSlot c b j))).val = (v j).val
    rw [cutOffset_cutSlot]
  le_iff s t := by
    refine ⟨fun h j => h (cutSlot c b j), fun h i => ?_⟩
    have v := h (cutOffset c i)
    change A.le (cutSlot c b (cutOffset c i)).val
      (s (cutSlot c b (cutOffset c i))).val (t (cutSlot c b (cutOffset c i))).val at v
    rwa [cutSlot_cutOffset] at v
  bot := rfl
  top := rfl

/-- Equality of corresponding finite sums of labels gives an isomorphism
of the corresponding block products, even when their lengths vary. -/
def matchBlocks {M : Type} [Add M] (B : M → Collapse.Order)
    (plus : ∀ a b, Iso (product (B a) (B b)) (B (a+b)))
    (A T : Family) (a t : Nat → M) (c d : Cuts)
    (ha : ∀ n, Iso (factorOrder A n) (B (a n))) (ht : ∀ n, Iso (factorOrder T n) (B (t n)))
    (h : ∀ b, blockLabel a (c.atN b) (c.predLength b) =
      blockLabel t (d.atN b) (d.predLength b)) : BlockIso A c.partition T d.partition := by
  let loc (b) : Iso (blockOrder A c.partition b) (blockOrder T d.partition b) := by
    apply Iso.trans ((cutWindow A c b).trans (realizeWindow B plus A a ha _ _))
    rw [h b]
    exact ((cutWindow T d b).trans (realizeWindow B plus T t ht _ _)).symm
  refine {
    forward := ⟨fun b => (loc b).toFun, ?_⟩
    backward := ⟨fun b => (loc b).invFun, ?_⟩
    left := fun b => (loc b).left, right := fun b => (loc b).right
    order_iff := fun b => (loc b).le_iff }
  · rintro b e (rfl | rfl)
    · exact (loc b).bot
    · exact (loc b).top
  · rintro b e (rfl | rfl)
    · exact (loc b).symm.bot
    · exact (loc b).symm.top

/-- Labeled restrictions with a single canonical empty graph. -/
def restriction (G : Graph) : (n : Nat) → StrictPresentation.Graph n
  | 0 => ⟨fun _ _ => False, fun _ _ h => h, fun _ h => h⟩
  | _+1 => ⟨fun i j => G.adj i.val j.val, fun _ _ h => G.symm h, fun i => G.loopless i.val⟩

private theorem restricted_edge (G : Graph) {n} (i j : Fin n) :
    (restriction G n).edge i j ↔ G.adj i.val j.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ _ => exact Iff.rfl

def inclusion (G : Graph) {a b : Nat} (h : a ≤ b) :
    StrictPresentation.Emb (restriction G a) (restriction G b) where
  map i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  injective _ _ h' := Fin.ext (congrArg (fun j : Fin b => j.val) h')
  induced i j := by simp only [restricted_edge]

def stepArrow (G : Graph) (i : Nat) : StrictPresentation.Arrow :=
  .ofEmb (inclusion G (Nat.le_succ i)) (Nat.lt_succ_self i)

/-- Local data used from the finite-embedding monoid. -/
structure Labels (M : Type) [Add M] where
  tag : StrictPresentation.Arrow → M
  compose : ∀ {a b c} {F : StrictPresentation.Graph a} {U : StrictPresentation.Graph b}
    {H : StrictPresentation.Graph c} (u : StrictPresentation.Emb F U)
    (v : StrictPresentation.Emb U H) (h : a < b) (k : b < c),
    tag (.ofEmb u h) + tag (.ofEmb v k) = tag (.ofEmb (u.thenEmb v) (Nat.lt_trans h k))

def presentedLabels : Labels StrictPresentation.Presented :=
  ⟨StrictPresentation.label, StrictPresentation.label_compose⟩


def span {M : Type} [Add M] (T : Labels M) (G : Graph) (a b : Nat) (h : a < b) : M :=
  T.tag (.ofEmb (inclusion G (Nat.le_of_lt h)) h)

theorem block_span {M : Type} [Add M] (T : Labels M) (G : Graph) (a k : Nat) :
    blockLabel (fun i => T.tag (stepArrow G i)) a k = span T G a (a+k+1) (by omega) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change blockLabel _ a k + T.tag (stepArrow G (a+k+1)) = _
    rw [ih]
    exact T.compose (inclusion G (b := a+k+1) (a := a) (by omega))
      (inclusion G (Nat.le_succ (a+k+1))) (by omega) (Nat.lt_succ_self _)

private theorem cut_span {M : Type} [Add M] (T : Labels M) (G : Graph) (c : Cuts) (b : Nat) :
    blockLabel (fun i => T.tag (stepArrow G i)) (c.atN b) (c.predLength b) =
      span T G (c.atN b) (c.atN (b+1)) (c.strict b) := by
  rw [block_span]
  simp only [c.stop b]

private abbrev stair {G H : Graph} (e : GraphIso G H) := backAndForth_of_iso e

private theorem mn {G H : Graph} (e : GraphIso G H) (k : Nat) :
    (stair e).m k < (stair e).n k := Nat.le_max_left _ _

private theorem nm {G H : Graph} (e : GraphIso G H) (k : Nat) :
    (stair e).n k < (stair e).m (k+1) := Nat.le_max_left _ _

private def gCuts {G H : Graph} (e : GraphIso G H) : Cuts :=
  ⟨(stair e).m, rfl, fun k => Nat.lt_trans (mn e k) (nm e k)⟩

private def hCuts {G H : Graph} (e : GraphIso G H) : Cuts where
  atN
    | 0 => 0
    | k+1 => (stair e).n k
  zero := rfl
  strict
    | 0 => mn e 0
    | k+1 => Nat.lt_trans (nm e k) (mn e (k+1))

private def alpha {G H : Graph} (e : GraphIso G H) (k : Nat) :
    StrictPresentation.Emb (restriction G ((stair e).m k)) (restriction H ((stair e).n k)) where
  map i := ⟨e.toFun i.val, (stair e).forward_lt k _ i.isLt⟩
  injective i j h := Fin.ext ((e.left_inv i.val).symm.trans
      ((congrArg e.invFun (congrArg (fun p : Fin ((stair e).n k) => p.val) h)).trans (e.left_inv j.val)))
  induced i j := by simp only [restricted_edge]; exact e.map_adj _ _

private def beta {G H : Graph} (e : GraphIso G H) (k : Nat) :
    StrictPresentation.Emb (restriction H ((stair e).n k)) (restriction G ((stair e).m (k+1))) where
  map i := ⟨e.invFun i.val, (stair e).backward_lt k _ i.isLt⟩
  injective i j h := Fin.ext ((e.right_inv i.val).symm.trans
      ((congrArg e.toFun (congrArg (fun p : Fin ((stair e).m (k+1)) => p.val) h)).trans (e.right_inv j.val)))
  induced i j := (restricted_edge H i j).trans (by
    rw [restricted_edge G, e.map_adj (e.invFun _) (e.invFun _), e.right_inv, e.right_inv])

private theorem emb_ext {a b} {G : StrictPresentation.Graph a} {H : StrictPresentation.Graph b}
    {u v : StrictPresentation.Emb G H} (h : ∀ i, u.map i = v.map i) : u = v := by
  cases u
  cases v
  congr
  exact funext h

private def middleArrow {G H : Graph} (e : GraphIso G H) (i : Nat) : StrictPresentation.Arrow :=
  if i%2 = 0 then .ofEmb (alpha e (i/2)) (mn e (i/2))
  else .ofEmb (beta e (i/2)) (nm e (i/2))

private theorem middle_even {G H : Graph} (e : GraphIso G H) (k : Nat) :
    middleArrow e (2*k) = .ofEmb (alpha e k) (mn e k) := by
  rw [middleArrow, if_pos (show (2*k)%2 = 0 by omega)]
  exact congrArg (fun j => StrictPresentation.Arrow.ofEmb (alpha e j) (mn e j)) (show 2*k/2 = k by omega)

private theorem middle_odd {G H : Graph} (e : GraphIso G H) (k : Nat) :
    middleArrow e (2*k+1) = .ofEmb (beta e k) (nm e k) := by
  rw [middleArrow, if_neg (show ¬(2*k+1)%2=0 by omega)]
  exact congrArg (fun j => StrictPresentation.Arrow.ofEmb (beta e j) (nm e j)) (show (2*k+1)/2 = k by omega)

private def pairsLeft : Cuts := ⟨fun k => 2*k, rfl, fun _ => by dsimp; omega⟩
private def pairsRight : Cuts where
  atN
    | 0 => 0
    | k+1 => 2*k+1
  zero := rfl
  strict := by intro k; cases k <;> dsimp <;> omega

private theorem leftLabels {M : Type} [Add M] (T : Labels M) {G H : Graph} (e : GraphIso G H) (k : Nat) :
    blockLabel (fun i => T.tag (stepArrow G i)) ((gCuts e).atN k) ((gCuts e).predLength k) =
      blockLabel (fun i => T.tag (middleArrow e i)) (pairsLeft.atN k) (pairsLeft.predLength k) := by
  rw [cut_span]
  have len : pairsLeft.predLength k = 1 := by unfold Cuts.predLength pairsLeft; dsimp; omega
  rw [len]
  change span T G ((stair e).m k) ((stair e).m (k+1)) _ =
    T.tag (middleArrow e (2*k)) + T.tag (middleArrow e (2*k+1))
  rw [middle_even, middle_odd, T.compose]
  have he : (alpha e k).thenEmb (beta e k) = inclusion G (Nat.le_trans (stair e |>.m_le_n k)
      (stair e |>.n_le_next_m k)) := emb_ext (fun i => Fin.ext (e.left_inv i.val))
  rw [he]
  rfl

private theorem rightLabels {M : Type} [Add M] (T : Labels M) {G H : Graph} (e : GraphIso G H) (k : Nat) :
    blockLabel (fun i => T.tag (stepArrow H i)) ((hCuts e).atN k) ((hCuts e).predLength k) =
      blockLabel (fun i => T.tag (middleArrow e i)) (pairsRight.atN k) (pairsRight.predLength k) := by
  rw [cut_span]
  cases k with
  | zero =>
    change span T H 0 ((stair e).n 0) _ = T.tag (middleArrow e (2*0))
    rw [middle_even]
    have he : alpha e 0 = inclusion H (Nat.zero_le _) := emb_ext (fun i => Fin.elim0 i)
    rw [he]
    rfl
  | succ k =>
    have len : pairsRight.predLength (k+1) = 1 := by unfold Cuts.predLength pairsRight; dsimp; omega
    rw [len]
    change span T H ((stair e).n k) ((stair e).n (k+1)) _ =
      T.tag (middleArrow e (2*k+1)) + T.tag (middleArrow e (2*k+1+1))
    rw [show 2*k+1+1 = 2*(k+1) by omega, middle_odd, middle_even, T.compose]
    have he : (beta e k).thenEmb (alpha e (k+1)) = inclusion H
        (Nat.le_trans ((stair e).n_le_next_m k) ((stair e).m_le_n (k+1))) :=
      emb_ext (fun i => Fin.ext (e.right_inv i.val))
    rw [he]
    rfl

/-- A normalized countable factor for a strict arrow. Its carrier may be finite. -/
structure NormalFactor where
  carrier : Nat → Prop
  le : Nat → Nat → Prop
  zero : carrier 0
  one : carrier 1

def NormalFactor.order (A : NormalFactor) : Collapse.Order where
  carrier := {n : Nat // A.carrier n}
  le a b := A.le a.val b.val
  bot := ⟨0,A.zero⟩
  top := ⟨1,A.one⟩

private def factorSequence (A : Nat → NormalFactor) : Family where
  carrier i := (A i).carrier
  le i := (A i).le
  zero i := (A i).zero
  one i := (A i).one

/-- Local Boolean realization data. The product law applies to two labels.
The remaining isomorphisms identify individual factors with their labels. -/
structure FactorData {M : Type} [Add M] (T : Labels M) (F : Factors) where
  algebra : M → Collapse.Order
  plus : ∀ a b, Iso (product (algebra a) (algebra b)) (algebra (a+b))
  arrow : StrictPresentation.Arrow → NormalFactor
  identified : ∀ f, Iso (arrow f).order (algebra (T.tag f))
  stage : ∀ G n, Iso (factorOrder (family F G) n) (algebra (T.tag (stepArrow G n)))

/-- Construct Lemma 4.2's alternating common refinement directly from any
graph isomorphism, strict composition, and the finite direct-product law. -/
noncomputable def commonRefinement {M : Type} [Add M] {T : Labels M} {F : Factors}
    (D : FactorData T F) {G H : Graph} (e : GraphIso G H) :
    CommonRefinement (family F G) (family F H) := by
  let A := factorSequence (fun i => D.arrow (middleArrow e i))
  let l := fun i => T.tag (middleArrow e i)
  have hf (i : Nat) : Iso (factorOrder A i) (D.algebra (l i)) := D.identified _
  exact {
    middle := A
    leftBlocks := (gCuts e).partition, middleLeft := pairsLeft.partition
    rightBlocks := (hCuts e).partition, middleRight := pairsRight.partition
    left := matchBlocks D.algebra D.plus _ A _ l _ _ (D.stage G) hf (leftLabels T e)
    right := matchBlocks D.algebra D.plus _ A _ l _ _ (D.stage H) hf (rightLabels T e) }

noncomputable def graphSumIso {M : Type} [Add M] {T : Labels M} {F : Factors}
    (D : FactorData T F) (L : FactorLaws F) {G H : Graph} (e : GraphIso G H) :
    BAIso (graphSum F L G) (graphSum F L H) :=
  CommonRefinement.iso L L (commonRefinement D e)

end FaithfulBorel.StrictForward
