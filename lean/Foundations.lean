import Std

namespace FaithfulBorel

/-- A sigma-algebra, expressed using predicates as sets. -/
structure SigmaSpace (X : Type) where
  measurable : (X → Prop) → Prop
  all : measurable (fun _ => True)
  compl : ∀ {p}, measurable p → measurable (fun x => ¬ p x)
  union : ∀ {p : Nat → X → Prop}, (∀ n, measurable (p n)) →
    measurable (fun x => ∃ n, p n x)

namespace SigmaSpace
variable {X Y : Type} (S : SigmaSpace X)

theorem congr {p q : X → Prop} (hp : S.measurable p) (h : ∀ x, p x ↔ q x) :
    S.measurable q := (funext fun x => propext (h x)) ▸ hp

theorem const (p : Prop) : S.measurable (fun _ => p) := by
  classical
  by_cases h : p
  · exact S.congr S.all (fun _ => iff_of_true trivial h)
  · exact S.congr (S.compl S.all) (fun _ => iff_of_false (fun hn => hn trivial) h)

theorem allNat {p : Nat → X → Prop} (h : ∀ n, S.measurable (p n)) :
    S.measurable (fun x => ∀ n, p n x) := by
  classical
  apply S.congr (S.compl (S.union (fun n => S.compl (h n))))
  intro x
  simp

theorem inter {p q : X → Prop} (hp : S.measurable p) (hq : S.measurable q) :
    S.measurable (fun x => p x ∧ q x) := by
  let t : Nat → X → Prop := fun n => if n = 0 then p else q
  have ht : ∀ n, S.measurable (t n) := by
    intro n
    by_cases h : n = 0 <;> simp [t, h, hp, hq]
  apply S.congr (S.allNat ht)
  intro x
  exact ⟨fun h => ⟨by simpa [t] using h 0, by simpa [t] using h 1⟩,
    fun h n => by by_cases e : n = 0 <;> simp [t, e, h.1, h.2]⟩

theorem imp {p q : X → Prop} (hp : S.measurable p) (hq : S.measurable q) :
    S.measurable (fun x => p x → q x) := by
  classical
  apply S.congr (S.compl (S.inter hp (S.compl hq)))
  intro x
  simp

def generated (atom : (X → Prop) → Prop) : SigmaSpace X where
  measurable p := ∀ S : SigmaSpace X, (∀ q, atom q → S.measurable q) → S.measurable p
  all S _ := S.all
  compl h S ha := S.compl (h S ha)
  union h S ha := S.union (fun n => h n S ha)

theorem ofAtom {atom : (X → Prop) → Prop} {p} (hp : atom p) :
    (generated atom).measurable p := fun _ h => h _ hp

def pullback (T : SigmaSpace Y) (f : X → Y) : SigmaSpace X where
  measurable p := ∃ q, T.measurable q ∧ ∀ x, p x ↔ q (f x)
  all := ⟨_, T.all, fun _ => Iff.rfl⟩
  compl := by
    rintro _ ⟨q, hq, h⟩
    exact ⟨_, T.compl hq, fun x => not_congr (h x)⟩
  union := by
    intro p h
    classical
    let q := fun n => Classical.choose (h n)
    have hq := fun n => Classical.choose_spec (h n)
    exact ⟨_, T.union (fun n => (hq n).1), fun x =>
      exists_congr (fun n => (hq n).2 x)⟩

def Map {X Y : Type} (S : SigmaSpace X) (T : SigmaSpace Y) (f : X → Y) : Prop :=
  ∀ p, T.measurable p → S.measurable (fun x => p (f x))

theorem map_generated {atom : (Y → Prop) → Prop} {f : X → Y}
    (h : ∀ p, atom p → S.measurable (fun x => p (f x))) :
    Map S (generated atom) f := by
  let test : SigmaSpace Y := {
    measurable := fun p => S.measurable (fun x => p (f x))
    all := S.all
    compl := fun hp => S.compl hp
    union := fun hp => S.union hp }
  exact fun p hp => hp test h

end SigmaSpace
end FaithfulBorel
