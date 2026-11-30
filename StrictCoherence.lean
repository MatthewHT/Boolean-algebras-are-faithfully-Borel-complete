import StrictTiling
import StrictCancel
import BlockLabels

namespace FaithfulBorel.StrictCoherence

open StrictPresentation
open FaithfulBorel.Collapse

/-- The part of the rigid Ketonen theorem used on the concrete strict
monoid. Orders here represent the corresponding Boolean algebras. -/
structure RigidFamily where
  algebra : Presented → Order
  plus : ∀ a b, Iso (product (algebra a) (algebra b)) (algebra (a+b))
  reflect : ∀ {a b}, Iso (algebra a) (algebra b) → a = b
  remainder : ∀ {a b}, a ≠ 0 → b ≠ 0 → ∀ D : Order, Iso (algebra b) (product (algebra a) D) →
    ∃ t, a + t = b ∧ ∀ s, s ≠ 0 → Nonempty (Iso (product D (algebra s)) (algebra (t+s)))

private def idIso (A : Order) : Iso A A where
  toFun := id
  invFun := id
  left _ := rfl
  right _ := rfl
  le_iff _ _ := Iff.rfl
  bot := rfl
  top := rfl

private def productAssoc (A B C : Order) : Iso (product (product A B) C) (product A (product B C)) where
  toFun x := (x.1.1, x.1.2, x.2)
  invFun x := ((x.1, x.2.1), x.2.2)
  left _ := rfl
  right _ := rfl
  le_iff _ _ := and_assoc
  bot := rfl
  top := rfl

private def emptyAt (n : Nat) : StrictPresentation.Graph n :=
  ⟨fun _ _ => False, fun _ _ h => h, fun _ h => h⟩

private def farTag (c : Nat) : Arrow :=
  Arrow.ofEmb (F := emptyAt (c+1)) (H := emptyAt (c+2))
    ⟨fun i => i.castSucc, fun _ _ h => Fin.ext (congrArg (fun z : Fin (c+2) => z.val) h),
      fun _ _ => Iff.rfl⟩ (by omega)

/-- A single rigidity decomposition of consecutive prefix factors yields
an actual embedding label. This uses the forced support and tiling
lemmas of the strict presentation. -/
theorem local_remainder (R : RigidFamily) {n a b : Nat} {K : StrictPresentation.Graph n}
    {F : StrictPresentation.Graph a} {H : StrictPresentation.Graph b}
    (p : Emb K F) (q : Emb K H) (hp : n < a) (hq : a < b) (D : Order)
    (split : Iso (R.algebra (label (.ofEmb q (Nat.lt_trans hp hq))))
      (product (R.algebra (label (.ofEmb p hp))) D)) :
    ∃ u : Emb F H, ∀ s : Presented, s ≠ 0 →
      Nonempty (Iso (product D (R.algebra s)) (R.algebra (label (.ofEmb u hq) + s))) := by
  obtain ⟨t, hsum, stable⟩ := R.remainder (label_ne_zero _) (label_ne_zero _) D split
  have recover : ∃ u : Emb F H, t = label (.ofEmb u hq) := by
    revert hsum
    refine Quotient.inductionOn t (fun w e => ?_)
    obtain ⟨world, hF, hH, tile⟩ := Detection.remainder_tiling p q hp hq w e.symm
    exact Detection.compress_tiling world F H hF hH hq w tile
  obtain ⟨u, rfl⟩ := recover
  exact ⟨u, stable⟩

/-- In the range proof, enlarge a cutoff by one known factor. This turns
the stable complementary factor into the exact factor required by the
extension clause of the Borel range criterion. -/
theorem extend_remainder (R : RigidFamily) {o a b c : Nat}
    {K : StrictPresentation.Graph o} {F : StrictPresentation.Graph a}
    {U : StrictPresentation.Graph b} {H : StrictPresentation.Graph c}
    (p : Emb K F) (q : Emb K U) (next : Emb U H)
    (hp : o < a) (hq : a < b) (hnext : b < c) (D : Order)
    (split : Iso (R.algebra (label (.ofEmb q (Nat.lt_trans hp hq))))
      (product (R.algebra (label (.ofEmb p hp))) D)) :
    ∃ v : Emb F H, Nonempty (Iso (product D (R.algebra (label (.ofEmb next hnext))))
      (R.algebra (label (.ofEmb v (Nat.lt_trans hq hnext))))) := by
  obtain ⟨u, stable⟩ := local_remainder R p q hp hq D split
  have actual := stable (label (.ofEmb next hnext)) (label_ne_zero _)
  exact ⟨u.thenEmb next, (label_compose u next hq hnext) ▸ actual⟩

/-- Two stable complementary factors determine the composite *as a
vertex map*. The proof multiplies by one far-right tag, transports
through the two stable isomorphisms, and cancels that tag in the
concrete presentation. -/
theorem successive_maps (R : RigidFamily) {a b c : Nat}
    {F : StrictPresentation.Graph a} {U : StrictPresentation.Graph b} {H : StrictPresentation.Graph c}
    (u : Emb F U) (v : Emb U H) (i : Emb F H) (hu : a < b) (hv : b < c)
    (D E : Order) (whole : Iso (product D E) (R.algebra (label (.ofEmb i (Nat.lt_trans hu hv)))))
    (left : ∀ s : Presented, s ≠ 0 →
      Nonempty (Iso (product D (R.algebra s)) (R.algebra (label (.ofEmb u hu) + s))))
    (right : ∀ s : Presented, s ≠ 0 →
      Nonempty (Iso (product E (R.algebra s)) (R.algebra (label (.ofEmb v hv) + s)))) :
    u.thenEmb v = i := by
  let A := label (.ofEmb u hu)
  let B := label (.ofEmb v hv)
  let I := label (.ofEmb i (Nat.lt_trans hu hv))
  let s := label (farTag c)
  have hs : s ≠ 0 := label_ne_zero _
  have hbs : B + s ≠ 0 := fun h => hs (conical _ _ h).2
  obtain ⟨hE⟩ := right s hs
  obtain ⟨hD⟩ := left (B+s) hbs
  have tagged : I + s = A + (B + s) :=
    R.reflect <| ((R.plus I s).symm).trans <| (whole.symm.prod (idIso _)).trans <|
      (productAssoc D E _).trans <| ((idIso D).prod hE).trans hD
  let joined := Arrow.ofEmb (u.thenEmb v) (Nat.lt_trans hu hv)
  have combined : I + s = label joined + s :=
    tagged.trans <| (add_assoc A B s).symm.trans <| congrArg (fun t => t+s) (label_compose u v hu hv)
  have eqA := Detection.label_injective (.ofEmb i (Nat.lt_trans hu hv)) joined
    (Detection.cancel_far_tag _ _ (farTag c) c (Nat.le_refl _) (Nat.le_refl _) (Nat.lt_succ_self _) combined)
  exact (eq_of_heq (Arrow.mk.inj eqA).2.2.2.2).symm

/-- The interleaved-prefix argument from the revised Section 4.
The input describes the Boolean-algebra factors from a nested ladder.
All compatibilities of the resulting graph embeddings are conclusions. -/
theorem coherent_trace (R : RigidFamily) (n : Nat → Nat)
    (F : (j : Nat) → StrictPresentation.Graph (n j)) (empty : StrictPresentation.Graph 0)
    (positive : ∀ j, 0 < n j) (strict : ∀ j, n j < n (j+1))
    (preMap : ∀ j, Emb empty (F j)) (skipMap : ∀ j, Emb (F j) (F (j+2)))
    (D : Nat → Order)
    (split : ∀ j, Nonempty (Iso (R.algebra (label (.ofEmb (preMap (j+1)) (positive _))))
      (product (R.algebra (label (.ofEmb (preMap j) (positive j)))) (D j))))
    (whole : ∀ j, Nonempty (Iso (product (D j) (D (j+1)))
      (R.algebra (label (.ofEmb (skipMap j) (Nat.lt_trans (strict j) (strict (j+1)))))))) :
    ∃ u : (j : Nat) → Emb (F j) (F (j+1)), ∀ j, (u j).thenEmb (u (j+1)) = skipMap j := by
  have recovered j := local_remainder R (preMap j) (preMap (j+1)) (positive j) (strict j)
    (D j) (Classical.choice (split j))
  let u := fun j => Classical.choose (recovered j)
  exact ⟨u, fun j => successive_maps R (u j) (u (j+1)) (skipMap j) (strict j) (strict (j+1))
    (D j) (D (j+1)) (Classical.choice (whole j)) (Classical.choose_spec (recovered j))
    (Classical.choose_spec (recovered (j+1)))⟩

end FaithfulBorel.StrictCoherence
