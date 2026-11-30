import Presentations
import RangeClass

namespace FaithfulBorel.RangeClass

/-- A sequence of nested principal blocks which exhausts the prefix ideal. -/
structure PrefixChain (A : BACode) (block : Nat → Nat → BACode → Prop)
    (extendsPrefix : Nat → Nat → Prop) where
  top : Nat → Nat
  label : Nat → Nat
  hasType : ∀ k, block (label k) (top k) A
  nested : ∀ k, A.le (top k) (top (k + 1))
  extendsLabel : ∀ k, extendsPrefix (label k) (label (k + 1))
  covers : ∀ a, prefixIdeal (fun i j (B : BACode) => B.le i j) block a A ↔
    ∃ k, A.le a (top k)

/-- Start from any tagged block in the nonempty ideal. At stage a, put
    element a under the next block whenever a belongs to the ideal, and
    still request a label extension when a lies outside it. -/
noncomputable def cofinalPrefixesOfCandidate {A : BACode}
    {block : Nat → Nat → BACode → Prop} {extendsPrefix : Nat → Nat → Prop}
    (hC : candidate (fun i j (B : BACode) => B.le i j) block extendsPrefix A) :
    PrefixChain A block extendsPrefix := by
  classical
  let I := fun a => prefixIdeal (fun i j (B : BACode) => B.le i j) block a A
  let Tagged := {t : Nat × Nat // I t.1 ∧ block t.2 t.1 A}
  have start : Nonempty Tagged := by
    obtain ⟨_, q, g, _, hg⟩ := hC.1.1
    exact ⟨⟨(q, g), ⟨q, g, A.boolean.refl q, hg⟩, hg⟩⟩
  have next (t : Tagged) (a : Nat) :
      ∃ u : Tagged, A.le t.val.1 u.val.1 ∧
        extendsPrefix t.val.2 u.val.2 ∧ (I a → A.le a u.val.1) := by
    by_cases ha : I a
    · obtain ⟨p, g, hp, ht, hle, he, hg⟩ :=
        hC.2 _ _ a t.property.1 t.property.2 ha
      exact ⟨⟨(p, g), hp, hg⟩, ht, he, fun _ => hle⟩
    · obtain ⟨p, g, hp, ht, _, he, hg⟩ :=
        hC.2 _ _ _ t.property.1 t.property.2 t.property.1
      exact ⟨⟨(p, g), hp, hg⟩, ht, he, fun h => (ha h).elim⟩
  let chain : Nat → Tagged :=
    Nat.rec (Classical.choice start) (fun a t => Classical.choose (next t a))
  have hnext (k : Nat) :
      A.le (chain k).val.1 (chain (k + 1)).val.1 ∧
      extendsPrefix (chain k).val.2 (chain (k + 1)).val.2 ∧
      (I k → A.le k (chain (k + 1)).val.1) :=
    Classical.choose_spec (next (chain k) k)
  refine {
    top := fun k => (chain k).val.1
    label := fun k => (chain k).val.2
    hasType := fun k => (chain k).property.2
    nested := fun k => (hnext k).1
    extendsLabel := fun k => (hnext k).2.1
    covers := ?_ }
  intro a
  constructor
  · exact fun ha => ⟨a + 1, (hnext a).2.2 ha⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, _, hk, (chain k).property.2⟩

/-- Strict increase of graph sizes along the chosen extension relation
    implies that the label sizes eventually exceed every finite bound. -/
theorem PrefixChain.unboundedSizes {A : BACode} {block extendsPrefix}
    (c : PrefixChain A block extendsPrefix) (size : Nat → Nat)
    (h : ∀ g j, extendsPrefix g j → size g < size j) :
    ∀ a, ∃ k, a < size (c.label k) := by
  have bound (k : Nat) : k ≤ size (c.label k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.le_trans (Nat.succ_le_succ ih) (h _ _ (c.extendsLabel k))
  exact fun a => ⟨a + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (bound _)⟩

end FaithfulBorel.RangeClass
