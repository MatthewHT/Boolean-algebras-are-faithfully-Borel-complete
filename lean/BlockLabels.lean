import Regroup

namespace FaithfulBorel.Collapse

open Regroup OnePoint

/-- Left-associated sum of the labels at stages start through start+k. -/
def blockLabel {M : Type} [Add M] (label : Nat → M) (start : Nat) : Nat → M
  | 0 => label start
  | k+1 => blockLabel label start k + label (start+k+1)

/-- Only order, bottom and top are needed to perform the regrouping. -/
structure Order where
  carrier : Type
  le : carrier → carrier → Prop
  bot : carrier
  top : carrier

structure Iso (A B : Order) where
  toFun : A.carrier → B.carrier
  invFun : B.carrier → A.carrier
  left : ∀ s, invFun (toFun s) = s
  right : ∀ t, toFun (invFun t) = t
  le_iff : ∀ s t, A.le s t ↔ B.le (toFun s) (toFun t)
  bot : toFun A.bot = B.bot
  top : toFun A.top = B.top

def Iso.symm {A B} (u : Iso A B) : Iso B A where
  toFun := u.invFun
  invFun := u.toFun
  left := u.right
  right := u.left
  le_iff s t := by simpa only [u.right] using (u.le_iff (u.invFun s) (u.invFun t)).symm
  bot := u.bot ▸ u.left A.bot
  top := u.top ▸ u.left A.top

def Iso.trans {A B C} (u : Iso A B) (v : Iso B C) : Iso A C where
  toFun s := v.toFun (u.toFun s)
  invFun t := u.invFun (v.invFun t)
  left s := by simp only [v.left, u.left]
  right t := by simp only [u.right, v.right]
  le_iff s t := (u.le_iff s t).trans (v.le_iff _ _)
  bot := by simp only [u.bot, v.bot]
  top := by simp only [u.top, v.top]

def product (A B : Order) : Order where
  carrier := A.carrier × B.carrier
  le p q := A.le p.1 q.1 ∧ B.le p.2 q.2
  bot := (A.bot,B.bot)
  top := (A.top,B.top)

def Iso.prod {A B C D} (u : Iso A C) (v : Iso B D) : Iso (product A B) (product C D) where
  toFun s := (u.toFun s.1, v.toFun s.2)
  invFun t := (u.invFun t.1, v.invFun t.2)
  left s := by cases s; simp only [u.left, v.left]
  right t := by cases t; simp only [u.right, v.right]
  le_iff s t := and_congr (u.le_iff _ _) (v.le_iff _ _)
  bot := Prod.ext u.bot v.bot
  top := Prod.ext u.top v.top

def factorOrder (A : Family) (n : Nat) : Order where
  carrier := Coordinate A n
  le x y := A.le n x.val y.val
  bot := ⟨0,A.zero n⟩
  top := ⟨1,A.one n⟩

def window (A : Family) (start k : Nat) : Order where
  carrier := (i : Fin (k+1)) → Coordinate A (start + i.val)
  le s t := ∀ i, A.le (start + i.val) (s i).val (t i).val
  bot _ := ⟨0,A.zero _⟩
  top _ := ⟨1,A.one _⟩

private def singleton (A : Family) (s : Nat) : Iso (window A s 0) (factorOrder A s) where
  toFun x := x 0
  invFun x i := ⟨x.val, by simpa only [show i.val = 0 by omega, Nat.add_zero] using x.property⟩
  left x := by
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    cases hi
    rfl
  right x := rfl
  le_iff x y := by
    refine ⟨fun h => h 0, fun h i => ?_⟩
    have hi : i = 0 := Fin.ext (by omega)
    cases hi
    exact h
  bot := rfl
  top := rfl

private def splitLast (A : Family) (s k : Nat) :
    Iso (window A s (k+1)) (product (window A s k) (factorOrder A (s+k+1))) where
  toFun t := (fun i => t i.castSucc, t (Fin.last (k+1)))
  invFun t := Fin.lastCases t.2 t.1
  left t := by
    funext i
    induction i using Fin.lastCases <;> simp [Fin.lastCases_castSucc, Fin.lastCases_last]
  right t := by
    apply Prod.ext
    · funext i
      exact Fin.lastCases_castSucc (n := k+1) (motive := fun j => Coordinate A (s+j.val))
        (last := t.2) (cast := t.1) i
    · exact Fin.lastCases_last (n := k+1) (motive := fun j => Coordinate A (s+j.val))
        (last := t.2) (cast := t.1)
  le_iff x y := by
    refine ⟨fun h => ⟨fun i => h i.castSucc, h (Fin.last (k+1))⟩, ?_⟩
    rintro ⟨h₁,h₂⟩ i
    induction i using Fin.lastCases with
    | last => exact h₂
    | cast i => exact h₁ i
  bot := rfl
  top := rfl

/-- Repeated binary splitting realizes every finite consecutive product. -/
def realizeWindow {M : Type} [Add M] (B : M → Order)
    (plus : ∀ a b, Iso (product (B a) (B b)) (B (a+b)))
    (A : Family) (label : Nat → M) (factor : ∀ i, Iso (factorOrder A i) (B (label i)))
    (start : Nat) : ∀ k, Iso (window A start k) (B (blockLabel label start k))
  | 0 => (singleton A start).trans (factor start)
  | k+1 => (splitLast A start k).trans
      (((realizeWindow B plus A label factor start k).prod (factor (start+k+1))).trans (plus _ _))

/-- The block numbered b contains stages b*(w+1) through b*(w+1)+w. -/
def byWidth (w : Nat) : Partition where
  block n := n / (w+1)
  mono := fun {i _} h => (Nat.le_div_iff_mul_le (Nat.zero_lt_succ _)).2
    (Nat.le_trans (Nat.div_mul_le_self i (w+1)) h)
  onto b := by
    refine ⟨b*(w+1), ?_⟩
    change b*(w+1)/(w+1) = b
    rw [Nat.mul_comm, Nat.mul_div_cancel_left _ (Nat.zero_lt_succ _)]

private def slotAt (w b : Nat) (i : Fin (w+1)) : Slot (byWidth w) b :=
  ⟨b*(w+1) + i.val, Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)⟩

private theorem slotBounds {w b : Nat} (i : Slot (byWidth w) b) :
    b*(w+1) ≤ i.val ∧ i.val < b*(w+1) + (w+1) := by
  have hi : i.val / (w+1) = b := i.property
  constructor
  · exact (Nat.le_div_iff_mul_le (Nat.zero_lt_succ _)).1 (Nat.le_of_eq hi.symm)
  · rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).1 (show i.val / (w+1) < b+1 by omega)

private def offset {w b : Nat} (i : Slot (byWidth w) b) : Fin (w+1) :=
  ⟨i.val - b*(w+1), by have := slotBounds i; omega⟩

private theorem at_offset {w b : Nat} (i : Slot (byWidth w) b) :
    slotAt w b (offset i) = i := Subtype.ext (Nat.add_sub_of_le (slotBounds i).1)

private theorem offset_at {w b : Nat} (i : Fin (w+1)) : offset (slotAt w b i) = i :=
  Fin.ext (Nat.add_sub_cancel_left _ _)

def blockOrder (A : Family) (P : Partition) (b : Nat) : Order where
  carrier := Block A P b
  le := blockLe A P b
  bot := bitBlock A P b 0 (Or.inl rfl)
  top := bitBlock A P b 1 (Or.inr rfl)

private def readWindow (A : Family) (w b : Nat) :
    Iso (blockOrder A (byWidth w) b) (window A (b*(w+1)) w) where
  toFun s i := s (slotAt w b i)
  invFun t i := ⟨(t (offset i)).val, by
    have he : b*(w+1)+(offset i).val = i.val := congrArg Subtype.val (at_offset i)
    exact he ▸ (t (offset i)).property⟩
  left s := by
    funext i
    apply Subtype.ext
    change (s (slotAt w b (offset i))).val = (s i).val
    rw [at_offset]
  right t := by
    funext i
    apply Subtype.ext
    change (t (offset (slotAt w b i))).val = (t i).val
    rw [offset_at]
  le_iff s t := by
    refine ⟨fun h i => h (slotAt w b i), fun h i => ?_⟩
    have v := h (offset i)
    change A.le (slotAt w b (offset i)).val
      (s (slotAt w b (offset i))).val (t (slotAt w b (offset i))).val at v
    rwa [at_offset] at v
  bot := rfl
  top := rfl

private def localIso {M : Type} [Add M] (B : M → Order)
    (plus : ∀ a b, Iso (product (B a) (B b)) (B (a+b)))
    (A T : Family) (a t : Nat → M)
    (ha : ∀ i, Iso (factorOrder A i) (B (a i))) (ht : ∀ i, Iso (factorOrder T i) (B (t i)))
    (w b : Nat) (h : blockLabel a (b*(w+1)) w = blockLabel t (b*(w+1)) w) :
    Iso (blockOrder A (byWidth w) b) (blockOrder T (byWidth w) b) := by
  apply Iso.trans ((readWindow A w b).trans (realizeWindow B plus A a ha _ w))
  rw [h]
  exact ((readWindow T w b).trans (realizeWindow B plus T t ht _ w)).symm

/-- A realization of monoid addition by Boolean direct products sends two
sequences with equal finite block labels to isomorphic one-point sums. -/
noncomputable def graphSum_iso_of_block_labels {M : Type} [Add M] (B : M → Order)
    (plus : ∀ a b, Iso (product (B a) (B b)) (B (a+b)))
    {F T : Factors} (L : FactorLaws F) (K : FactorLaws T) (G H : Graph)
    (a t : Nat → M) (ha : ∀ i, Iso (factorOrder (family F G) i) (B (a i)))
    (ht : ∀ i, Iso (factorOrder (family T H) i) (B (t i)))
    (w : Nat) (h : ∀ b, blockLabel a (b*(w+1)) w = blockLabel t (b*(w+1)) w) :
    BAIso (graphSum F L G) (graphSum T K H) := by
  let loc := fun b => localIso B plus (family F G) (family T H) a t ha ht w b (h b)
  apply Regroup.graphSum_iso L K (P := byWidth w) (Q := byWidth w)
  refine {
    forward := ⟨fun b => (loc b).toFun, ?_⟩
    backward := ⟨fun b => (loc b).invFun, ?_⟩
    left := fun b => (loc b).left
    right := fun b => (loc b).right
    order_iff := fun b => (loc b).le_iff }
  · rintro b e (rfl | rfl)
    · exact (loc b).bot
    · exact (loc b).top
  · rintro b e (rfl | rfl)
    · exact (loc b).symm.bot
    · exact (loc b).symm.top

end FaithfulBorel.Collapse
