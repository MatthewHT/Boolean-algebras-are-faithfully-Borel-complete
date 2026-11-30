import Foundations

namespace FaithfulBorel.RangeClass

variable {X : Type}

/-- `block g q x` says that the principal factor below element `q` of
algebra `x` has the fixed Boolean-algebra type for finite prefix code `g`. -/
def prefixIdeal (leAt block : Nat → Nat → X → Prop) (a : Nat) (x : X) : Prop :=
  ∃ q g, leAt a q x ∧ block g q x

private def joinIsTop (leAt : Nat → Nat → X → Prop) (a p : Nat) (x : X) : Prop :=
  ∀ t, leAt a t x → leAt p t x → ∀ u, leAt u t x

/-- A proper ideal is maximal iff adjoining any element outside the ideal
generates the whole algebra, equivalently iff that element has join one
with some member of the ideal. Directedness expresses closure under joins
for a downward closed set. All tests use just the order on the algebra. -/
def maximalIdeal (leAt : Nat → Nat → X → Prop) (I : Nat → X → Prop) (x : X) : Prop :=
  (∃ a, I a x) ∧
  (∀ a b, I b x → leAt a b x → I a x) ∧
  (∀ a b, I a x → I b x → ∃ p, I p x ∧ leAt a p x ∧ leAt b p x) ∧
  (∃ a, ¬ I a x) ∧
  (∀ a, ¬ I a x → ∃ p, I p x ∧ joinIsTop leAt a p x)

/-- The class C proposed in Lemma 4.4. The relation `extendsPrefix g h`
includes the strict extension requirement on the associated finite graphs. -/
def candidate (leAt block : Nat → Nat → X → Prop)
    (extendsPrefix : Nat → Nat → Prop) (x : X) : Prop :=
  let I := prefixIdeal leAt block
  maximalIdeal leAt I x ∧
  ∀ q g a, I q x → block g q x → I a x →
    ∃ p h, I p x ∧ leAt q p x ∧ leAt a p x ∧ extendsPrefix g h ∧ block h p x

/-- Claim 1, Borelness. The only model-theoretic input is the Borelness of
each fixed principal-factor type test. All further quantifiers are countable. -/
theorem candidate_measurable (S : SigmaSpace X)
    (leAt block : Nat → Nat → X → Prop) (extendsPrefix : Nat → Nat → Prop)
    (hle : ∀ a b, S.measurable (leAt a b)) (hblock : ∀ g a, S.measurable (block g a)) :
    S.measurable (candidate leAt block extendsPrefix) := by
  have hI (a : Nat) : S.measurable (prefixIdeal leAt block a) :=
    S.union (fun q => S.union (fun g => S.inter (hle a q) (hblock g q)))
  have hTop (a p : Nat) : S.measurable (joinIsTop leAt a p) :=
    S.allNat (fun t => S.imp (hle a t) (S.imp (hle p t) (S.allNat (fun u => hle u t))))
  have hMax : S.measurable (maximalIdeal leAt (prefixIdeal leAt block)) := by
    unfold maximalIdeal
    repeat' first
      | exact hI _
      | exact hle _ _
      | exact hTop _ _
      | apply S.inter
      | apply S.compl
      | apply S.imp
      | apply S.allNat <;> intro i
      | apply S.union <;> intro i
  apply S.inter hMax
  repeat' first
    | exact hI _
    | exact hle _ _
    | exact hblock _ _
    | exact S.const _
    | apply S.inter
    | apply S.imp
    | apply S.allNat <;> intro i
    | apply S.union <;> intro i

private theorem forall_relabel (f : Nat → Nat) (onto : ∀ y, ∃ x, f x = y)
    {P Q : Nat → Prop} (h : ∀ i, P i ↔ Q (f i)) :
    (∀ i, P i) ↔ (∀ i, Q i) := by
  constructor
  · intro hp i
    obtain ⟨j, rfl⟩ := onto i
    exact (h j).mp (hp j)
  · exact fun hq i => (h i).mpr (hq (f i))

private theorem exists_relabel (f : Nat → Nat) (onto : ∀ y, ∃ x, f x = y)
    {P Q : Nat → Prop} (h : ∀ i, P i ↔ Q (f i)) :
    (∃ i, P i) ↔ (∃ i, Q i) := by
  constructor
  · rintro ⟨i, hp⟩
    exact ⟨f i, (h i).mp hp⟩
  · rintro ⟨i, hq⟩
    obtain ⟨j, rfl⟩ := onto i
    exact ⟨j, (h j).mpr hq⟩

/-- Claim 1, invariance under relabeling the elements of a presentation.
The prefix codes refer to fixed finite graphs and stay fixed. -/
theorem candidate_congr (leAt block : Nat → Nat → X → Prop)
    (extendsPrefix : Nat → Nat → Prop) {x y : X}
    (f : Nat → Nat) (onto : ∀ b, ∃ a, f a = b)
    (hle : ∀ a b, leAt a b x ↔ leAt (f a) (f b) y)
    (hblock : ∀ g a, block g a x ↔ block g (f a) y) :
    candidate leAt block extendsPrefix x ↔ candidate leAt block extendsPrefix y := by
  let I := prefixIdeal leAt block
  have hI (a : Nat) : I a x ↔ I (f a) y :=
    exists_relabel f onto (fun q => exists_congr (fun g => and_congr (hle a q) (hblock g q)))
  have hTop (a p : Nat) : joinIsTop leAt a p x ↔ joinIsTop leAt (f a) (f p) y :=
    forall_relabel f onto (fun t => imp_congr (hle a t) (imp_congr (hle p t)
      (forall_relabel f onto (fun u => hle u t))))
  have hMax : maximalIdeal leAt I x ↔ maximalIdeal leAt I y := by
    unfold maximalIdeal
    repeat' first
      | exact hI _
      | exact hle _ _
      | exact hTop _ _
      | apply and_congr
      | apply not_congr
      | apply imp_congr
      | apply forall_relabel f onto <;> intro i
      | apply exists_relabel f onto <;> intro i
  apply and_congr hMax
  apply forall_relabel f onto
  intro q
  apply forall_congr'
  intro g
  apply forall_relabel f onto
  intro a
  apply imp_congr (hI q)
  apply imp_congr (hblock g q)
  apply imp_congr (hI a)
  apply exists_relabel f onto
  intro p
  apply exists_congr
  intro h
  exact and_congr (hI p) (and_congr (hle q p)
    (and_congr (hle a p) (and_congr Iff.rfl (hblock h p))))

end FaithfulBorel.RangeClass
