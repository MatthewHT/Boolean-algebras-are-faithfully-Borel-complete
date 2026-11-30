import Foundations
import BackAndForth

namespace FaithfulBorel

abbrev OrderTable := Nat → Nat → Prop

def IsMeet (r : OrderTable) (a b m : Nat) := ∀ t, r t m ↔ r t a ∧ r t b
def IsJoin (r : OrderTable) (a b j : Nat) := ∀ t, r j t ↔ r a t ∧ r b t

/-- A bounded, complemented distributive lattice, specified by its order.
    All fields are propositions, so the order table determines the code. -/
structure BooleanOrder (r : OrderTable) : Prop where
  refl : ∀ a, r a a
  antisymm : ∀ a b, r a b → r b a → a = b
  trans : ∀ a b c, r a b → r b c → r a c
  meets : ∀ a b, ∃ m, IsMeet r a b m
  joins : ∀ a b, ∃ j, IsJoin r a b j
  bounds_complements : ∃ z u, (∀ a, r z a) ∧ (∀ a, r a u) ∧
    ∀ a, ∃ b, IsMeet r a b z ∧ IsJoin r a b u
  distrib : ∀ a b c j m u v, IsJoin r b c j → IsMeet r a j m →
    IsMeet r a b u → IsMeet r a c v → IsJoin r u v m

structure BACode where
  le : OrderTable
  boolean : BooleanOrder le

/-- An order isomorphism of Boolean algebras preserves all Boolean operations. -/
structure BAIso (A B : BACode) where
  f : Nat → Nat
  g : Nat → Nat
  left_inv : ∀ n, g (f n) = n
  right_inv : ∀ n, f (g n) = n
  order_iff : ∀ a b, A.le a b ↔ B.le (f a) (f b)

def BAIso.symm {A B : BACode} (i : BAIso A B) : BAIso B A where
  f := i.g
  g := i.f
  left_inv := i.right_inv
  right_inv := i.left_inv
  order_iff a b := by simpa only [i.right_inv] using (i.order_iff (i.g a) (i.g b)).symm

def BAIso.trans {A B C : BACode} (i : BAIso A B) (j : BAIso B C) : BAIso A C where
  f x := j.f (i.f x)
  g x := i.g (j.g x)
  left_inv x := by simp only [j.left_inv, i.left_inv]
  right_inv x := by simp only [i.right_inv, j.right_inv]
  order_iff a b := (i.order_iff a b).trans (j.order_iff _ _)

def graphSpace : SigmaSpace Graph :=
  SigmaSpace.generated (fun p => ∃ i j, p = fun G => G.adj i j)

def baSpace : SigmaSpace BACode :=
  SigmaSpace.generated (fun p => ∃ i j, p = fun B => B.le i j)

theorem measurable_order (a b : Nat) : baSpace.measurable (fun B => B.le a b) :=
  SigmaSpace.ofAtom ⟨a, b, rfl⟩

theorem measurable_edge (a b : Nat) : graphSpace.measurable (fun G => G.adj a b) :=
  SigmaSpace.ofAtom ⟨a, b, rfl⟩

theorem SigmaSpace.iffSet {X : Type} (S : SigmaSpace X) {p q : X → Prop}
    (hp : S.measurable p) (hq : S.measurable q) : S.measurable (fun x => p x ↔ q x) :=
  S.congr (S.inter (S.imp hp hq) (S.imp hq hp)) (fun _ => ⟨fun h => ⟨h.1, h.2⟩,
    fun h => ⟨h.mp, h.mpr⟩⟩)

/- Any countable finitary relational signature may be enumerated, with unused
   symbols fixed to empty in the model class when padding is needed. Function
   symbols and constants have their usual relational encodings. -/
abbrev RelCode (arity : Nat → Nat) := (s : Nat) → (Fin (arity s) → Nat) → Prop

def relSpace (arity : Nat → Nat) : SigmaSpace (RelCode arity) :=
  SigmaSpace.generated (fun p => ∃ s t, p = fun A => A s t)

def RelIso {arity : Nat → Nat} (A B : RelCode arity) : Prop :=
  ∃ f g : Nat → Nat, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
    ∀ s t, A s t ↔ B s (fun i => f (t i))

structure ModelClass where
  arity : Nat → Nat
  models : RelCode arity → Prop
  borel : (relSpace arity).measurable models
  invariant : ∀ A B, RelIso A B → models A → models B

abbrev ModelClass.Carrier (K : ModelClass) := Subtype K.models
def ModelClass.space (K : ModelClass) : SigmaSpace K.Carrier :=
  (relSpace K.arity).pullback Subtype.val

def SatImage {X Y : Type} (e : Y → Y → Prop) (f : X → Y) (p : X → Prop) (y : Y) :=
  ∃ x, p x ∧ e (f x) y

/-- Definition 1.10, using the Borelness of the saturated full range. -/
structure IsFaithfulReduction {X Y : Type} (S : SigmaSpace X) (T : SigmaSpace Y)
    (eX : X → X → Prop) (eY : Y → Y → Prop) (f : X → Y) : Prop where
  borel : SigmaSpace.Map S T f
  iso_iff : ∀ x y, eX x y ↔ eY (f x) (f y)
  range_borel : T.measurable (SatImage eY f (fun _ => True))

def FaithfullyBorelComplete {Y : Type} (T : SigmaSpace Y) (e : Y → Y → Prop) :=
  ∀ K : ModelClass, ∃ f : K.Carrier → Y,
    IsFaithfulReduction K.space T (fun A B => RelIso A.val B.val) e f

abbrev GraphEq (G H : Graph) := Nonempty (GraphIso G H)
abbrev BAEq (A B : BACode) := Nonempty (BAIso A B)

def GraphIso.trans {A B C : Graph} (i : GraphIso A B) (j : GraphIso B C) :
    GraphIso A C where
  toFun x := j.toFun (i.toFun x)
  invFun x := i.invFun (j.invFun x)
  left_inv x := by simp only [j.left_inv, i.left_inv]
  right_inv x := by simp only [i.right_inv, j.right_inv]
  map_adj a b := (i.map_adj a b).trans (j.map_adj _ _)

end FaithfulBorel
