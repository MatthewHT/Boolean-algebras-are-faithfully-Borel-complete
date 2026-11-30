import Std

/-!
# Faithful Borel completeness of countable Boolean algebras

This file proves the manuscript theorem for countable relational model classes.
It also proves the graph-to-Boolean-algebra comparison statement, including
Borel saturation of the image of every invariant Borel graph class.

* `FaithfulBorel.booleanAlgebras_faithfullyBorelCompleteForModelClasses` states the model-class theorem.
* `FaithfulBorel.booleanAlgebras_faithfullyBorelComplete` states the graph-coding theorem.
* `FaithfulBorel.RigidKetonen.rigidKetonen` gives the Boolean representation and direct-factor conclusions.

The only import is `Std` from Lean 4.36.0. To check the file, run
`lean FaithfulBorel436.lean`.
-/

/-! ## Source module FaithfulBorel -/
section
/-! ## The finite-embedding monoid and the faithful graph reduction -/


/-! ## Borel spaces and measurable maps -/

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

/-! ## Graphs, Boolean orders and classes of countable structures -/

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

/-! ## The one-point sum as a Borel map on codes -/

namespace FaithfulBorel.OnePoint

/-- Sections of the product used in the one-point sum. The endpoint is common
to the entire tail. The labels 0 and 1 stand for bottom and top. -/
def Section (a : Nat → Nat) : Prop :=
  ∃ e : Nat, (e = 0 ∨ e = 1) ∧ ∃ N, ∀ i, N ≤ i → a i = e

/-- A fixed enumeration of the eventually constant sections of Nat^Nat.
It is independent of the input graph and of all factor presentations. -/
structure Catalog where
  val : Nat → Nat → Nat
  section_val : ∀ k, Section (val k)
  covers : ∀ a, Section a → ∃ k, val k = a
  unique : ∀ {i j}, val i = val j → i = j

/-- Closure under coordinatewise Boolean operations. The two hypotheses
record the operation's truth table on the endpoints in every factor. -/
theorem binary_section {a b : Nat → Nat} (ha : Section a) (hb : Section b)
    (op : Nat → Nat → Nat → Nat) (bitOp : Nat → Nat → Nat)
    (bound : ∀ e f, (e = 0 ∨ e = 1) → (f = 0 ∨ f = 1) →
      bitOp e f = 0 ∨ bitOp e f = 1)
    (table : ∀ i e f, (e = 0 ∨ e = 1) → (f = 0 ∨ f = 1) →
      op i e f = bitOp e f) : Section (fun i => op i (a i) (b i)) := by
  obtain ⟨e, he, m, hm⟩ := ha
  obtain ⟨f, hf, n, hn⟩ := hb
  refine ⟨bitOp e f, bound e f he hf, max m n, ?_⟩
  intro i hi
  change op i (a i) (b i) = bitOp e f
  rw [hm i (by omega), hn i (by omega), table i e f he hf]

theorem complement_section {a : Nat → Nat} (ha : Section a)
    (flip : Nat → Nat → Nat) (h0 : ∀ i, flip i 0 = 1)
    (h1 : ∀ i, flip i 1 = 0) : Section (fun i => flip i (a i)) := by
  obtain ⟨e, he, n, hn⟩ := ha
  rcases he with rfl | rfl
  · exact ⟨1, Or.inr rfl, n, fun i hi => (congrArg (flip i) (hn i hi)).trans (h0 i)⟩
  · exact ⟨0, Or.inl rfl, n, fun i hi => (congrArg (flip i) (hn i hi)).trans (h1 i)⟩

/-- A fixed factor for every stage and every finite-input code. The carrier
can vary, including finite algebras. The relevant factors are nontrivial
and have normalized presentations with bottom 0 and top 1. -/
structure Factors where
  carrier : Nat → Nat → Nat → Prop
  zero_mem : ∀ n c, carrier n c 0
  one_mem : ∀ n c, carrier n c 1
  le : Nat → Nat → Nat → Nat → Prop

variable {X : Type} (S : SigmaSpace X)

/-- A countable-valued parameter with measurable fibers can be used to
select between countably many measurable predicates. -/
private theorem select {code : X → Nat} (hc : ∀ k, S.measurable (fun x => code x = k))
    {p : Nat → X → Prop} (hp : ∀ k, S.measurable (p k)) :
    S.measurable (fun x => p (code x) x) := by
  apply S.congr (S.union (fun k => S.inter (hc k) (hp k)))
  intro x
  constructor
  · rintro ⟨k, hk, h⟩
    rwa [hk]
  · exact fun h => ⟨code x, rfl, h⟩

def Valid (C : Catalog) (F : Factors) (code : X → Nat → Nat) (x : X) (k : Nat) : Prop :=
  ∀ n, F.carrier n (code x n) (C.val k n)

theorem valid_measurable (C : Catalog) (F : Factors) (code : X → Nat → Nat)
    (hc : ∀ n k, S.measurable (fun x => code x n = k)) (k : Nat) :
    S.measurable (fun x => Valid C F code x k) := by
  apply S.allNat
  intro n
  exact select S (hc n) (fun c => S.const (F.carrier n c (C.val k n)))

/-- Diagonalizing against the first m entries gives arbitrarily large valid
indices, even if every factor is just the two-element algebra. -/
theorem valid_unbounded (C : Catalog) (F : Factors) (code : X → Nat → Nat)
    (x : X) (m : Nat) : ∃ k, m ≤ k ∧ Valid C F code x k := by
  let a := fun i => if i < m ∧ C.val i i = 0 then 1 else 0
  have ha : Section a := ⟨0, Or.inl rfl, m, fun i hi => by simp [a, Nat.not_lt.mpr hi]⟩
  obtain ⟨k, hk⟩ := C.covers a ha
  refine ⟨k, ?_, ?_⟩
  · have h := congrFun hk k
    by_cases hkm : k < m
    · by_cases h0 : C.val k k = 0 <;> simp [a, hkm, h0] at h
    · omega
  · intro i
    rw [hk]
    simp only [a]
    split
    · exact F.one_mem _ _
    · exact F.zero_mem _ _

private theorem has_least {P : Nat → Prop} (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
      classical
      by_cases ex : ∃ j, j < k ∧ P j
      · obtain ⟨j, hj, hp⟩ := ex
        exact ih j hj hp
      · exact ⟨k, hk, fun j hj => Nat.le_of_not_lt (fun hlt => ex ⟨j, hlt, hj⟩)⟩

private noncomputable def next (p : X → Nat → Prop)
    (hunb : ∀ x m, ∃ k, m ≤ k ∧ p x k) (x : X) (m : Nat) : Nat :=
  Classical.choose (has_least (hunb x m))

private theorem next_spec {p : X → Nat → Prop}
    (hu : ∀ x m, ∃ k, m ≤ k ∧ p x k) (x : X) (m : Nat) :
    (m ≤ next p hu x m ∧ p x (next p hu x m)) ∧
      ∀ j, (m ≤ j ∧ p x j) → next p hu x m ≤ j :=
  Classical.choose_spec (has_least (hu x m))

private theorem next_measurable {p : X → Nat → Prop}
    (hp : ∀ k, S.measurable (fun x => p x k)) (hu : ∀ x m, ∃ k, m ≤ k ∧ p x k)
    (m i : Nat) : S.measurable (fun x => next p hu x m = i) := by
  apply S.congr (S.inter (S.inter (S.const (m ≤ i)) (hp i))
    (S.allNat (fun j => S.imp (S.inter (S.const (m ≤ j)) (hp j)) (S.const (i ≤ j)))))
  intro x
  obtain ⟨h₁, h₂⟩ := next_spec hu x m
  constructor
  · rintro ⟨hi, hmin⟩
    exact Nat.le_antisymm (h₂ i hi) (hmin _ h₁)
  · rintro rfl
    exact ⟨h₁, h₂⟩

/-- Enumerate the admissible sections in order of their catalog indices. -/
noncomputable def enum (p : X → Nat → Prop)
    (hu : ∀ x m, ∃ k, m ≤ k ∧ p x k) (x : X) : Nat → Nat
  | 0 => next p hu x 0
  | n + 1 => next p hu x (enum p hu x n + 1)

theorem enum_mem {p : X → Nat → Prop} (hu : ∀ x m, ∃ k, m ≤ k ∧ p x k) (x : X) :
    ∀ n, p x (enum p hu x n)
  | 0 => (next_spec hu x 0).1.2
  | n + 1 => (next_spec hu x (enum p hu x n + 1)).1.2

theorem enum_increases {p : X → Nat → Prop} (hu : ∀ x m, ∃ k, m ≤ k ∧ p x k)
    (x : X) (n : Nat) : enum p hu x n < enum p hu x (n+1) :=
  (next_spec hu x (enum p hu x n + 1)).1.1

theorem enum_injective {p : X → Nat → Prop} (hu : ∀ x m, ∃ k, m ≤ k ∧ p x k)
    (x : X) {i j : Nat} (he : enum p hu x i = enum p hu x j) : i = j := by
  have mono : ∀ n k, enum p hu x n < enum p hu x (n + k + 1) := by
    intro n k
    induction k with
    | zero => exact enum_increases hu x n
    | succ k ih => exact Nat.lt_trans ih (enum_increases hu x (n + k + 1))
  rcases Nat.lt_trichotomy i j with h | h | h
  · have h' := mono i (j - i - 1)
    rw [show i + (j - i - 1) + 1 = j by omega] at h'
    omega
  · exact h
  · have h' := mono j (i - j - 1)
    rw [show j + (i - j - 1) + 1 = i by omega] at h'
    omega

theorem enum_surjective {p : X → Nat → Prop} (hu : ∀ x m, ∃ k, m ≤ k ∧ p x k)
    (x : X) (j : Nat) (hj : p x j) : ∃ n, enum p hu x n = j := by
  have bound (n : Nat) : n ≤ enum p hu x n := by
    induction n with
    | zero => omega
    | succ n ih =>
        have h := enum_increases hu x n
        omega
  obtain ⟨n, hn, hmin⟩ := has_least (P := fun k => j ≤ enum p hu x k) ⟨j, bound j⟩
  refine ⟨n, Nat.le_antisymm ?_ hn⟩
  cases n with
  | zero => exact (next_spec hu x 0).2 j ⟨Nat.zero_le _, hj⟩
  | succ n =>
      have hlt : enum p hu x n < j := by
        apply Nat.lt_of_not_ge
        exact fun h => Nat.not_succ_le_self n (hmin n h)
      exact (next_spec hu x (enum p hu x n + 1)).2 j ⟨hlt, hj⟩

/- Enumerate all endpoint sections once. This auxiliary construction allows
the presentation to be used without assuming a countability theorem. -/
private def pack : Nat → Nat → Nat
  | 0, b => 2*b + 1
  | a+1, b => 2 * pack a b

private theorem pack_inj {a b c d : Nat} (h : pack a b = pack c d) :
    a = c ∧ b = d := by
  induction a generalizing c with
  | zero =>
      cases c with
      | zero => exact ⟨rfl, by simp [pack] at h; omega⟩
      | succ c => simp only [pack] at h; omega
  | succ a ih =>
      cases c with
      | zero => simp only [pack] at h; omega
      | succ c =>
          simp only [pack] at h
          obtain ⟨rfl, rfl⟩ := ih (c := c) (by omega)
          exact ⟨rfl,rfl⟩

private def initialCode (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pack (s n) (initialCode s n)

private theorem initialCode_agree {s t : Nat → Nat} {n : Nat}
    (h : initialCode s n = initialCode t n) : ∀ k, k < n → s k = t k := by
  induction n with
  | zero => omega
  | succ n ih =>
      obtain ⟨hn, hp⟩ := pack_inj h
      intro k hk
      by_cases hkn : k = n
      · exact hkn ▸ hn
      · exact ih hp k (by omega)

private abbrev Raw := {s : Nat → Nat // Section s}

private noncomputable def tailBit (s : Raw) := Classical.choose s.property

private noncomputable def cutoff (s : Raw) :=
  Classical.choose (Classical.choose_spec s.property).2

private theorem tail_spec (s : Raw) (i : Nat) (h : cutoff s ≤ i) :
    s.val i = tailBit s := Classical.choose_spec (Classical.choose_spec s.property).2 i h

private noncomputable def rawCode (s : Raw) :=
  pack (cutoff s) (pack (tailBit s) (initialCode s.val (cutoff s)))

private theorem rawCode_inj {s t : Raw} (h : rawCode s = rawCode t) : s = t := by
  obtain ⟨hc, hr⟩ := pack_inj h
  obtain ⟨he, hi⟩ := pack_inj hr
  rw [← hc] at hi
  apply Subtype.ext
  funext k
  by_cases hk : k < cutoff s
  · exact initialCode_agree hi k hk
  · exact (tail_spec s k (by omega)).trans (he.trans (tail_spec t k (by omega)).symm)

private noncomputable def readRaw (k : Nat) : Raw := by
  classical
  exact if h : ∃ s, rawCode s = k then Classical.choose h
    else ⟨fun _ => 0, 0, Or.inl rfl, 0, fun _ _ => rfl⟩

private theorem readRaw_code (s : Raw) : readRaw (rawCode s) = s := by
  have hex : ∃ t, rawCode t = rawCode s := ⟨s, rfl⟩
  simp only [readRaw, dite_eq_left hex]
  exact rawCode_inj (Classical.choose_spec hex)

private def used (_ : Unit) (k : Nat) := ∃ s, rawCode s = k

private theorem used_unbounded (u : Unit) (m : Nat) : ∃ k, m ≤ k ∧ used u k := by
  let a := fun i => if i < m ∧ (readRaw i).val i = 0 then 1 else 0
  let s : Raw := ⟨a, 0, Or.inl rfl, m, fun i hi => by simp [a, Nat.not_lt.mpr hi]⟩
  refine ⟨rawCode s, ?_, s, rfl⟩
  have h := congrFun (congrArg Subtype.val (readRaw_code s)) (rawCode s)
  change (readRaw (rawCode s)).val (rawCode s) = a (rawCode s) at h
  by_cases hs : rawCode s < m
  · by_cases hz : (readRaw (rawCode s)).val (rawCode s) = 0 <;> simp [a, hs, hz] at h
  · omega

/-- A catalog built by coding the finite initial segment and the tail bit. -/
noncomputable def canonicalCatalog : Catalog where
  val i := (readRaw (enum used used_unbounded () i)).val
  section_val i := (readRaw (enum used used_unbounded () i)).property
  covers a ha := by
    let s : Raw := ⟨a, ha⟩
    obtain ⟨i, hi⟩ := enum_surjective used_unbounded () (rawCode s) ⟨s, rfl⟩
    exact ⟨i, congrArg Subtype.val ((congrArg readRaw hi).trans (readRaw_code s))⟩
  unique := by
    intro i j h
    obtain ⟨s, hs⟩ := enum_mem used_unbounded () i
    obtain ⟨t, ht⟩ := enum_mem used_unbounded () j
    change (readRaw (enum used used_unbounded () i)).val =
      (readRaw (enum used used_unbounded () j)).val at h
    rw [← hs, ← ht, readRaw_code, readRaw_code] at h
    exact enum_injective used_unbounded () (hs.symm.trans ((congrArg rawCode (Subtype.ext h)).trans ht))

theorem enum_measurable {p : X → Nat → Prop} (hp : ∀ k, S.measurable (fun x => p x k))
    (hu : ∀ x m, ∃ k, m ≤ k ∧ p x k) (n i : Nat) :
    S.measurable (fun x => enum p hu x n = i) := by
  induction n generalizing i with
  | zero => exact next_measurable S hp hu 0 i
  | succ n ih =>
      exact select S ih (fun k => next_measurable S hp hu (k + 1) i)

noncomputable def index (C : Catalog) (F : Factors) (code : X → Nat → Nat) :
    X → Nat → Nat := enum (Valid C F code) (valid_unbounded C F code)

/-- Every element of the restricted product has exactly one natural-number
name in this presentation. -/
theorem section_has_unique_name (C : Catalog) (F : Factors) (code : X → Nat → Nat)
    (x : X) (a : Nat → Nat) (ha : Section a) (hv : ∀ n, F.carrier n (code x n) (a n)) :
    ∃ i, C.val (index C F code x i) = a ∧
      ∀ j, C.val (index C F code x j) = a → j = i := by
  obtain ⟨k, hk⟩ := C.covers a ha
  have hvk : Valid C F code x k := fun n => hk ▸ hv n
  obtain ⟨i, hi⟩ := enum_surjective (valid_unbounded C F code) x k hvk
  have hia : C.val (index C F code x i) = a := (congrArg C.val hi).trans hk
  exact ⟨i, hia, fun j hj => enum_injective _ x (C.unique (hj.trans hia.symm))⟩

/-- The fixed-domain order code of the one-point sum. -/
def orderCode (C : Catalog) (F : Factors) (code : X → Nat → Nat) (x : X)
    (i j : Nat) : Prop :=
  ∀ n, F.le n (code x n) (C.val (index C F code x i) n) (C.val (index C F code x j) n)

theorem orderCode_measurable (C : Catalog) (F : Factors) (code : X → Nat → Nat)
    (hc : ∀ n k, S.measurable (fun x => code x n = k)) (i j : Nat) :
    S.measurable (fun x => orderCode C F code x i j) := by
  have hi (a b : Nat) : S.measurable (fun x => index C F code x a = b) :=
    enum_measurable S (valid_measurable S C F code hc) (valid_unbounded C F code) a b
  apply S.allNat
  intro n
  apply select S (hi i) (p := fun k x =>
    F.le n (code x n) (C.val k n) (C.val (index C F code x j) n))
  intro k
  apply select S (hi j) (p := fun l x => F.le n (code x n) (C.val k n) (C.val l n))
  intro l
  exact select S (hc n) (fun c => S.const (F.le n c (C.val k n) (C.val l n)))

/-- Encode a fixed list of adjacency questions in a natural number. -/
noncomputable def edgeBits (G : Graph) : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b) :: qs => by
      classical
      exact 2 * edgeBits G qs + if G.adj a b then 1 else 0

theorem edgeBits_measurable (qs : List (Nat × Nat)) (k : Nat) :
    graphSpace.measurable (fun G => edgeBits G qs = k) := by
  classical
  induction qs generalizing k with
  | nil => exact graphSpace.const (0 = k)
  | cons ab qs ih =>
      obtain ⟨a,b⟩ := ab
      apply select graphSpace ih (p := fun t G =>
        (2 * t + if G.adj a b then 1 else 0) = k)
      intro t
      apply graphSpace.congr (graphSpace.inter
        (graphSpace.imp (measurable_edge a b) (graphSpace.const (2*t+1=k)))
        (graphSpace.imp (graphSpace.compl (measurable_edge a b)) (graphSpace.const (2*t+0=k))))
      intro G
      by_cases h : G.adj a b <;> simp [h]

def prefixQuestions (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun i => (List.range n).map (fun j => (i,j)))

/-- At stage n the code reads the whole adjacency table on [n+1], which
determines both the graphs and the inclusion at that stage. -/
noncomputable def graphPrefix (G : Graph) (n : Nat) : Nat :=
  edgeBits G (prefixQuestions (n+1))

theorem graphSum_order_borel (C : Catalog) (F : Factors) (i j : Nat) :
    graphSpace.measurable (fun G => orderCode C F graphPrefix G i j) :=
  orderCode_measurable graphSpace C F graphPrefix
    (fun n => edgeBits_measurable (prefixQuestions (n+1))) i j

/-- Boolean operations on a normalized factor. Laws involving factor
elements are restricted to its carrier. -/
structure FactorOps (D : Nat → Prop) (R : Nat → Nat → Prop) where
  inf : Nat → Nat → Nat
  sup : Nat → Nat → Nat
  neg : Nat → Nat
  inf_mem : ∀ {a b}, D a → D b → D (inf a b)
  sup_mem : ∀ {a b}, D a → D b → D (sup a b)
  neg_mem : ∀ {a}, D a → D (neg a)
  refl : ∀ {a}, D a → R a a
  antisymm : ∀ {a b}, D a → D b → R a b → R b a → a = b
  trans : ∀ {a b c}, D a → D b → D c → R a b → R b c → R a c
  lower : ∀ {a}, D a → R 0 a
  upper : ∀ {a}, D a → R a 1
  inf_iff : ∀ {a b t}, D a → D b → D t → (R t (inf a b) ↔ R t a ∧ R t b)
  sup_iff : ∀ {a b t}, D a → D b → D t → (R (sup a b) t ↔ R a t ∧ R b t)
  inf_neg : ∀ {a}, D a → inf a (neg a) = 0
  sup_neg : ∀ {a}, D a → sup a (neg a) = 1
  distrib : ∀ {a b c}, D a → D b → D c → inf a (sup b c) = sup (inf a b) (inf a c)
  inf_bits : ∀ e f, (e = 0 ∨ e = 1) → (f = 0 ∨ f = 1) → inf e f = min e f
  sup_bits : ∀ e f, (e = 0 ∨ e = 1) → (f = 0 ∨ f = 1) → sup e f = max e f
  neg_zero : neg 0 = 1
  neg_one : neg 1 = 0

abbrev FactorLaws (F : Factors) := ∀ n c, FactorOps (F.carrier n c) (F.le n c)

private theorem of_operations (r : OrderTable) (z u : Nat)
    (inf sup : Nat → Nat → Nat) (neg : Nat → Nat)
    (refl : ∀ a, r a a) (anti : ∀ a b, r a b → r b a → a = b)
    (trans : ∀ a b c, r a b → r b c → r a c) (lower : ∀ a, r z a) (upper : ∀ a, r a u)
    (meet : ∀ a b, IsMeet r a b (inf a b)) (join : ∀ a b, IsJoin r a b (sup a b))
    (neg₁ : ∀ a, inf a (neg a) = z) (neg₂ : ∀ a, sup a (neg a) = u)
    (dist : ∀ a b c, inf a (sup b c) = sup (inf a b) (inf a c)) : BooleanOrder r := by
  have mu {a b t} (h : IsMeet r a b t) : t = inf a b := anti _ _
    ((meet a b t).2 ((h t).1 (refl t)))
    ((h _).2 ((meet a b _).1 (refl _)))
  have ju {a b t} (h : IsJoin r a b t) : t = sup a b := anti _ _
    ((h _).2 ((join a b _).1 (refl _)))
    ((join a b t).2 ((h t).1 (refl t)))
  refine ⟨refl, anti, trans, fun a b => ⟨_, meet a b⟩, fun a b => ⟨_, join a b⟩,
    ⟨z, u, lower, upper, fun a => ⟨neg a, neg₁ a ▸ meet a (neg a), neg₂ a ▸ join a (neg a)⟩⟩, ?_⟩
  intro a b c j m p q hj hm hp hq
  rw [ju hj] at hm
  rw [mu hm, mu hp, mu hq, dist]
  exact join _ _

/-- The coordinatewise algebra is closed on the eventually-zero/one
sections. Transfer its operations along the enumeration onto Nat. -/
theorem orderCode_boolean (C : Catalog) (F : Factors) (L : FactorLaws F)
    (code : X → Nat → Nat) (x : X) : BooleanOrder (orderCode C F code x) := by
  let v := fun i => C.val (index C F code x i)
  let D := fun n => F.carrier n (code x n)
  let A := fun n => L n (code x n)
  have mem (i n) : D n (v i n) := enum_mem (valid_unbounded C F code) x i n
  have tail (i) : Section (v i) := C.section_val _
  let Good := fun a : Nat → Nat => Section a ∧ ∀ n, D n (a n)
  have named (a : Nat → Nat) (h : Good a) : ∃ i, v i = a :=
    let ⟨i, hi, _⟩ := section_has_unique_name C F code x a h.1 h.2
    ⟨i, hi⟩
  let name (a : Nat → Nat) (h : Good a) : Nat := Classical.choose (named a h)
  have read (a) (h : Good a) : v (name a h) = a := Classical.choose_spec (named a h)
  have ext {i j} (h : ∀ n, v i n = v j n) : i = j :=
    enum_injective _ x (C.unique (funext h))
  have lo : Good (fun _ => 0) := ⟨⟨0, Or.inl rfl, 0, fun _ _ => rfl⟩, fun _ => F.zero_mem _ _⟩
  have hi : Good (fun _ => 1) := ⟨⟨1, Or.inr rfl, 0, fun _ _ => rfl⟩, fun _ => F.one_mem _ _⟩
  have meetGood (a b) : Good (fun n => (A n).inf (v a n) (v b n)) := by
    refine ⟨binary_section (tail a) (tail b) _ min ?_ (fun n => (A n).inf_bits),
      fun n => (A n).inf_mem (mem a n) (mem b n)⟩
    rintro e f (rfl | rfl) (rfl | rfl) <;> decide
  have joinGood (a b) : Good (fun n => (A n).sup (v a n) (v b n)) := by
    refine ⟨binary_section (tail a) (tail b) _ max ?_ (fun n => (A n).sup_bits),
      fun n => (A n).sup_mem (mem a n) (mem b n)⟩
    rintro e f (rfl | rfl) (rfl | rfl) <;> decide
  have negGood (a) : Good (fun n => (A n).neg (v a n)) :=
    ⟨complement_section (tail a) _ (fun n => (A n).neg_zero) (fun n => (A n).neg_one),
      fun n => (A n).neg_mem (mem a n)⟩
  let z := name _ lo
  let u := name _ hi
  let inf := fun a b => name _ (meetGood a b)
  let sup := fun a b => name _ (joinGood a b)
  let neg := fun a => name _ (negGood a)
  have hz (n) : v z n = 0 := congrFun (read _ lo) n
  have hu (n) : v u n = 1 := congrFun (read _ hi) n
  have hm (a b n) : v (inf a b) n = (A n).inf (v a n) (v b n) := congrFun (read _ (meetGood a b)) n
  have hj (a b n) : v (sup a b) n = (A n).sup (v a n) (v b n) := congrFun (read _ (joinGood a b)) n
  have hn (a n) : v (neg a) n = (A n).neg (v a n) := congrFun (read _ (negGood a)) n
  apply of_operations _ z u inf sup neg
  · exact fun a n => (A n).refl (mem a n)
  · exact fun a b hab hba => ext (fun n => (A n).antisymm (mem a n) (mem b n) (hab n) (hba n))
  · exact fun a b c hab hbc n => (A n).trans (mem a n) (mem b n) (mem c n) (hab n) (hbc n)
  · intro a n
    change F.le n (code x n) (v z n) (v a n)
    rw [hz]
    exact (A n).lower (mem a n)
  · intro a n
    change F.le n (code x n) (v a n) (v u n)
    rw [hu]
    exact (A n).upper (mem a n)
  · intro a b t
    have h (n) : F.le n (code x n) (v t n) (v (inf a b) n) ↔
        F.le n (code x n) (v t n) (v a n) ∧ F.le n (code x n) (v t n) (v b n) := by
      rw [hm]
      exact (A n).inf_iff (mem a n) (mem b n) (mem t n)
    exact ⟨fun q => ⟨fun n => ((h n).1 (q n)).1, fun n => ((h n).1 (q n)).2⟩,
      fun ⟨p, q⟩ n => (h n).2 ⟨p n, q n⟩⟩
  · intro a b t
    have h (n) : F.le n (code x n) (v (sup a b) n) (v t n) ↔
        F.le n (code x n) (v a n) (v t n) ∧ F.le n (code x n) (v b n) (v t n) := by
      rw [hj]
      exact (A n).sup_iff (mem a n) (mem b n) (mem t n)
    exact ⟨fun q => ⟨fun n => ((h n).1 (q n)).1, fun n => ((h n).1 (q n)).2⟩,
      fun ⟨p, q⟩ n => (h n).2 ⟨p n, q n⟩⟩
  · exact fun a => ext (fun n => by rw [hm, hn, hz, (A n).inf_neg (mem a n)])
  · exact fun a => ext (fun n => by rw [hj, hn, hu, (A n).sup_neg (mem a n)])
  · exact fun a b c => ext (fun n => by
      rw [hm, hj, hj, hm, hm, (A n).distrib (mem a n) (mem b n) (mem c n)])

/-- Definition 4.1, for a supplied catalog of normalized Boolean factors. -/
def graphSum (F : Factors) (L : FactorLaws F) (G : Graph) : BACode :=
  ⟨orderCode canonicalCatalog F graphPrefix G, orderCode_boolean canonicalCatalog F L graphPrefix G⟩

theorem graphSum_borel (F : Factors) (L : FactorLaws F) :
    SigmaSpace.Map graphSpace baSpace (graphSum F L) := by
  apply graphSpace.map_generated
  rintro p ⟨i,j,rfl⟩
  exact graphSum_order_borel canonicalCatalog F i j

end FaithfulBorel.OnePoint

namespace FaithfulBorel.Regroup

open OnePoint

/-- A partition into nonempty finite consecutive intervals, in increasing
order. Monotonicity and surjectivity ensure that its block numbers go to infinity. -/
structure Partition where
  block : Nat → Nat
  mono : ∀ {i j}, i ≤ j → block i ≤ block j
  onto : ∀ b, ∃ i, block i = b

theorem Partition.bounded (P : Partition) (b : Nat) :
    ∃ N, ∀ i, P.block i = b → i < N := by
  obtain ⟨N, hN⟩ := P.onto (b+1)
  refine ⟨N, fun i hi => ?_⟩
  apply Nat.lt_of_not_ge
  intro h
  have := P.mono h
  omega

structure Family where
  carrier : Nat → Nat → Prop
  le : Nat → Nat → Nat → Prop
  zero : ∀ n, carrier n 0
  one : ∀ n, carrier n 1

def family (F : Factors) (G : Graph) : Family where
  carrier n := F.carrier n (graphPrefix G n)
  le n := F.le n (graphPrefix G n)
  zero _ := F.zero_mem _ _
  one _ := F.one_mem _ _

abbrev Coordinate (A : Family) (i : Nat) := {a : Nat // A.carrier i a}
abbrev Stream (A : Family) := (i : Nat) → Coordinate A i
abbrev Slot (P : Partition) (b : Nat) := {i : Nat // P.block i = b}
abbrev Block (A : Family) (P : Partition) (b : Nat) := (i : Slot P b) → Coordinate A i.val

def blockLe (A : Family) (P : Partition) (b : Nat) (s t : Block A P b) :=
  ∀ i, A.le i.val (s i).val (t i).val

def bitBlock (A : Family) (P : Partition) (b e : Nat) (he : e = 0 ∨ e = 1) :
    Block A P b := fun i => ⟨e, he.elim (fun h => h ▸ A.zero i.val) (fun h => h ▸ A.one i.val)⟩

structure BlockMap (A : Family) (P : Partition) (B : Family) (Q : Partition) where
  map : ∀ b, Block A P b → Block B Q b
  map_bit : ∀ b e he, map b (bitBlock A P b e he) = bitBlock B Q b e he

/-- Isomorphisms of corresponding finite block products. All four laws are
local to a single block. -/
structure BlockIso (A : Family) (P : Partition) (B : Family) (Q : Partition) where
  forward : BlockMap A P B Q
  backward : BlockMap B Q A P
  left : ∀ b s, backward.map b (forward.map b s) = s
  right : ∀ b t, forward.map b (backward.map b t) = t
  order_iff : ∀ b s t, blockLe A P b s t ↔ blockLe B Q b (forward.map b s) (forward.map b t)

private def restrictTo {A : Family} (P : Partition) (s : Stream A) (b : Nat) : Block A P b :=
  fun i => s i.val

private def assemble {A : Family} (P : Partition) (s : ∀ b, Block A P b) : Stream A :=
  fun i => s (P.block i) ⟨i,rfl⟩

private theorem restrict_assemble {A : Family} (P : Partition) (s : ∀ b, Block A P b) (b : Nat) :
    restrictTo P (assemble P s) b = s b := by
  funext i
  obtain ⟨i, rfl⟩ := i
  rfl

def applyBlocks {A B : Family} {P Q : Partition} (m : BlockMap A P B Q)
    (s : Stream A) : Stream B :=
  assemble Q (fun b => m.map b (restrictTo P s b))

private theorem restrict_apply {A B : Family} {P Q : Partition} (m : BlockMap A P B Q)
    (s : Stream A) (b : Nat) : restrictTo Q (applyBlocks m s) b = m.map b (restrictTo P s b) :=
  restrict_assemble _ _ _

theorem same_tail {A B : Family} {P Q : Partition} (m : BlockMap A P B Q)
    (s : Stream A) (hs : Section (fun i => (s i).val)) :
    Section (fun j => (applyBlocks m s j).val) := by
  obtain ⟨e, he, N, hN⟩ := hs
  obtain ⟨M, hM⟩ := Q.onto (P.block N + 1)
  refine ⟨e, he, M, ?_⟩
  intro j hj
  have hb : P.block N < Q.block j := Nat.lt_of_lt_of_le
    (hM ▸ Nat.lt_succ_self _) (Q.mono hj)
  have hconst : restrictTo P s (Q.block j) = bitBlock A P (Q.block j) e he := by
    funext i
    apply Subtype.ext
    apply hN
    apply Nat.le_of_not_lt
    intro hit
    have bad := P.mono (Nat.le_of_lt hit)
    rw [i.property] at bad
    omega
  have h := congrFun ((congrArg (m.map _) hconst).trans (m.map_bit _ e he)) ⟨j,rfl⟩
  exact congrArg Subtype.val h

theorem reverse_apply {A B : Family} {P Q : Partition} (m : BlockMap A P B Q)
    (r : BlockMap B Q A P) (hr : ∀ b t, r.map b (m.map b t) = t) (s : Stream A) :
    applyBlocks r (applyBlocks m s) = s := by
  funext i
  change r.map (P.block i) (restrictTo Q (applyBlocks m s) _) ⟨i,rfl⟩ = _
  rw [restrict_apply, hr]
  rfl

def streamLe (A : Family) (s t : Stream A) := ∀ i, A.le i (s i).val (t i).val

private theorem streamLe_iff {A : Family} (P : Partition) (s t : Stream A) :
    streamLe A s t ↔ ∀ b, blockLe A P b (restrictTo P s b) (restrictTo P t b) :=
  ⟨fun h _ i => h i.val, fun h i => h (P.block i) ⟨i,rfl⟩⟩

theorem apply_order {A B : Family} {P Q : Partition} (m : BlockIso A P B Q)
    (s t : Stream A) : streamLe A s t ↔ streamLe B (applyBlocks m.forward s) (applyBlocks m.forward t) := by
  rw [streamLe_iff P, streamLe_iff Q]
  apply forall_congr'
  intro b
  rw [restrict_apply, restrict_apply]
  exact m.order_iff b _ _

noncomputable def present (F : Factors) (G : Graph) (i : Nat) : Stream (family F G) :=
  fun n => ⟨canonicalCatalog.val (index canonicalCatalog F graphPrefix G i) n,
    enum_mem (valid_unbounded canonicalCatalog F graphPrefix) G i n⟩

theorem present_inj (F : Factors) (G : Graph) {i j : Nat} (h : present F G i = present F G j) :
    i = j := by
  apply enum_injective (valid_unbounded canonicalCatalog F graphPrefix) G
  apply canonicalCatalog.unique
  exact funext (fun n => congrArg Subtype.val (congrFun h n))

theorem present_onto (F : Factors) (G : Graph) (s : Stream (family F G))
    (hs : Section (fun n => (s n).val)) : ∃ i, present F G i = s := by
  obtain ⟨i, hi, _⟩ := section_has_unique_name canonicalCatalog F graphPrefix G _ hs (fun n => (s n).property)
  exact ⟨i, funext (fun n => Subtype.ext (congrFun hi n))⟩

theorem present_tail (F : Factors) (G : Graph) (i : Nat) :
    Section (fun n => (present F G i n).val) := canonicalCatalog.section_val _

private noncomputable def transfer {F T : Factors} {G H : Graph} {P Q : Partition}
    (m : BlockMap (family F G) P (family T H) Q) (i : Nat) : Nat :=
  Classical.choose (present_onto T H _ (same_tail m (present F G i) (present_tail F G i)))

private theorem transfer_spec {F T : Factors} {G H : Graph} {P Q : Partition}
    (m : BlockMap (family F G) P (family T H) Q) (i : Nat) :
    present T H (transfer m i) = applyBlocks m (present F G i) :=
  Classical.choose_spec (present_onto T H _ (same_tail m (present F G i) (present_tail F G i)))

/-- Regrouping along cofinal finite consecutive blocks preserves the
one-point sum. The inputs only compare the corresponding block products. -/
noncomputable def graphSum_iso {F T : Factors} (L : FactorLaws F) (K : FactorLaws T)
    {G H : Graph} {P Q : Partition} (m : BlockIso (family F G) P (family T H) Q) :
    BAIso (graphSum F L G) (graphSum T K H) where
  f := transfer m.forward
  g := transfer m.backward
  left_inv i := by
    apply present_inj F G
    rw [transfer_spec, transfer_spec, reverse_apply _ _ m.left]
  right_inv i := by
    apply present_inj T H
    rw [transfer_spec, transfer_spec, reverse_apply _ _ m.right]
  order_iff i j := by
    change streamLe (family F G) (present F G i) (present F G j) ↔
      streamLe (family T H) (present T H (transfer m.forward i)) (present T H (transfer m.forward j))
    rw [transfer_spec, transfer_spec]
    exact apply_order m _ _

/-- The alternating sequence of factors in Lemma 4.2. The two partitions of
the middle sequence may differ. All comparisons remain finite products. -/
structure CommonRefinement (A B : Family) where
  middle : Family
  leftBlocks : Partition
  middleLeft : Partition
  rightBlocks : Partition
  middleRight : Partition
  left : BlockIso A leftBlocks middle middleLeft
  right : BlockIso B rightBlocks middle middleRight

private noncomputable def through {F T : Factors} {G H : Graph} {A : Family}
    {P Q R U : Partition} (l : BlockMap (family F G) P A Q) (r : BlockMap A R (family T H) U)
    (i : Nat) : Nat :=
  Classical.choose (present_onto T H _ (same_tail r _ (same_tail l _ (present_tail F G i))))

private theorem through_spec {F T : Factors} {G H : Graph} {A : Family}
    {P Q R U : Partition} (l : BlockMap (family F G) P A Q) (r : BlockMap A R (family T H) U)
    (i : Nat) : present T H (through l r i) = applyBlocks r (applyBlocks l (present F G i)) :=
  Classical.choose_spec (present_onto T H _ (same_tail r _ (same_tail l _ (present_tail F G i))))

/-- Pass through a shared refinement. For the argument in the paper the
middle coordinates consist of the alternating forward/backward factors. -/
noncomputable def CommonRefinement.iso {F T : Factors} (L : FactorLaws F) (K : FactorLaws T)
    {G H : Graph} (w : CommonRefinement (family F G) (family T H)) :
    BAIso (graphSum F L G) (graphSum T K H) where
  f := through w.left.forward w.right.backward
  g := through w.right.forward w.left.backward
  left_inv i := by
    apply present_inj F G
    rw [through_spec, through_spec, reverse_apply _ _ w.right.right, reverse_apply _ _ w.left.left]
  right_inv i := by
    apply present_inj T H
    rw [through_spec, through_spec, reverse_apply _ _ w.left.right, reverse_apply _ _ w.right.left]
  order_iff i j := by
    change streamLe (family F G) (present F G i) (present F G j) ↔
      streamLe (family T H) (present T H _) (present T H _)
    rw [through_spec, through_spec, apply_order w.right, reverse_apply _ _ w.right.right,
      reverse_apply _ _ w.right.right]
    exact apply_order w.left _ _

end FaithfulBorel.Regroup

namespace FaithfulBorel.OnePoint

/-- The characteristic section of the interval of stages [a,b). -/
def intervalBit (a b i : Nat) := if a ≤ i ∧ i < b then 1 else 0

private theorem interval_named (F : Factors) (G : Graph) (a b : Nat) :
    ∃ k, canonicalCatalog.val (index canonicalCatalog F graphPrefix G k) = intervalBit a b := by
  have sec : Section (intervalBit a b) :=
    ⟨0, Or.inl rfl, b, fun i hi => by simp [intervalBit, Nat.not_lt.mpr hi]⟩
  have mem : ∀ n, F.carrier n (graphPrefix G n) (intervalBit a b n) := by
    intro n
    unfold intervalBit
    split
    · exact F.one_mem _ _
    · exact F.zero_mem _ _
  obtain ⟨k, hk, _⟩ := section_has_unique_name canonicalCatalog F graphPrefix G _ sec mem
  exact ⟨k, hk⟩

/-- The element whose lower interval is the product of stages a through b−1. -/
noncomputable def intervalTop (F : Factors) (G : Graph) (a b : Nat) : Nat :=
  Classical.choose (interval_named F G a b)

theorem intervalTop_at (F : Factors) (G : Graph) (a b n : Nat) :
    canonicalCatalog.val (index canonicalCatalog F graphPrefix G (intervalTop F G a b)) n =
      intervalBit a b n := congrFun (Classical.choose_spec (interval_named F G a b)) n

/-- Each clopen lies below a finite prefix or contains every sufficiently
    late stage. This follows solely from the common zero/one tail. -/
theorem boundedPrefix_or_containsTail (F : Factors) (L : FactorLaws F) (G : Graph) (p : Nat) :
    (∃ n, (graphSum F L G).le p (intervalTop F G 0 n)) ∨
      ∃ n, ∀ j, n ≤ j → (graphSum F L G).le (intervalTop F G j (j+1)) p := by
  let v := fun k => canonicalCatalog.val (index canonicalCatalog F graphPrefix G k)
  have mem (i : Nat) : F.carrier i (graphPrefix G i) (v p i) :=
    enum_mem (valid_unbounded canonicalCatalog F graphPrefix) G p i
  obtain ⟨e, he, n, hn⟩ := canonicalCatalog.section_val (index canonicalCatalog F graphPrefix G p)
  rcases he with rfl | rfl
  · left
    refine ⟨n, ?_⟩
    intro i
    change F.le i (graphPrefix G i) (v p i) (v (intervalTop F G 0 n) i)
    have hi := intervalTop_at F G 0 n i
    change v (intervalTop F G 0 n) i = _ at hi
    rw [hi]
    by_cases h : i < n
    · simpa [intervalBit, h] using (L i (graphPrefix G i)).upper (mem i)
    · have h0 : v p i = 0 := hn i (Nat.le_of_not_lt h)
      rw [h0]
      simpa [intervalBit, h] using (L i (graphPrefix G i)).refl (F.zero_mem _ _)
  · right
    refine ⟨n, ?_⟩
    intro j hj i
    change F.le i (graphPrefix G i) (v (intervalTop F G j (j+1)) i) (v p i)
    have hi := intervalTop_at F G j (j+1) i
    change v (intervalTop F G j (j+1)) i = _ at hi
    rw [hi]
    by_cases h : i = j
    · subst i
      have h1 : v p j = 1 := hn j hj
      rw [h1]
      simpa [intervalBit] using (L j (graphPrefix G j)).refl (F.one_mem _ _)
    · have h' : ¬ (j ≤ i ∧ i < j + 1) := by omega
      simpa only [intervalBit, ite_eq_right h'] using (L i (graphPrefix G i)).lower (mem i)

/-- Isomorphism of principal factors, whose carriers may be finite. -/
structure PrincipalIso (A B : BACode) (a b : Nat) where
  f : {x // A.le x a} → {y // B.le y b}
  g : {y // B.le y b} → {x // A.le x a}
  left_inv : ∀ x, g (f x) = x
  right_inv : ∀ y, f (g y) = y
  order_iff : ∀ x y, A.le x.val y.val ↔ B.le (f x).val (f y).val

def restrictPrincipal {A B : BACode} (e : BAIso A B) (a : Nat) :
    PrincipalIso A B a (e.f a) where
  f x := ⟨e.f x.val, (e.order_iff _ _).mp x.property⟩
  g y := ⟨e.g y.val, (e.order_iff _ _).mpr (by simpa only [e.right_inv] using y.property)⟩
  left_inv x := Subtype.ext (e.left_inv x.val)
  right_inv y := Subtype.ext (e.right_inv y.val)
  order_iff x y := e.order_iff x.val y.val

/-- If distant stages cannot be principal factors below p, its image
    under any isomorphism misses the compactification point. Proving the
    exclusion for prefix labels requires the realization and monoid laws. -/
theorem image_below_finite_prefix {A : BACode} (F : Factors) (L : FactorLaws F)
    (G : Graph) (e : BAIso A (graphSum F L G)) (p : Nat)
    (exclude : ∃ m, ∀ j, m ≤ j → ∀ q, A.le q p →
      ¬ Nonempty (PrincipalIso A (graphSum F L G) q (intervalTop F G j (j+1)))) :
    ∃ n, (graphSum F L G).le (e.f p) (intervalTop F G 0 n) := by
  rcases boundedPrefix_or_containsTail F L G (e.f p) with bound | ⟨n, tail⟩
  · exact bound
  · obtain ⟨m, hm⟩ := exclude
    let j := max m n
    let s := intervalTop F G j (j+1)
    have hs : (graphSum F L G).le s (e.f p) := tail j (Nat.le_max_right _ _)
    have hq : A.le (e.g s) p := (e.order_iff _ _).mpr (by simpa only [e.right_inv] using hs)
    have iso := restrictPrincipal e (e.g s)
    rw [e.right_inv] at iso
    exact (hm j (Nat.le_max_left _ _) (e.g s) hq ⟨iso⟩).elim

end FaithfulBorel.OnePoint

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

abbrev product (A B : Order) : Order where
  carrier := A.carrier × B.carrier
  le p q := A.le p.1 q.1 ∧ B.le p.2 q.2
  bot := (A.bot,B.bot)
  top := (A.top,B.top)

def Iso.prod {A B C D} (u : Iso A C) (v : Iso B D) : Iso (product A B) (product C D) where
  toFun s := (u.toFun s.1, v.toFun s.2)
  invFun t := (u.invFun t.1, v.invFun t.2)
  left s := Prod.ext (u.left s.1) (v.left s.2)
  right t := Prod.ext (u.right t.1) (v.right t.2)
  le_iff s t := and_congr (u.le_iff s.1 t.1) (v.le_iff s.2 t.2)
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

def blockOrder (A : Family) (P : Partition) (b : Nat) : Order where
  carrier := Block A P b
  le := blockLe A P b
  bot := bitBlock A P b 0 (Or.inl rfl)
  top := bitBlock A P b 1 (Or.inr rfl)


end FaithfulBorel.Collapse

/-! ## Section 3. The monoid of strictly size-increasing embeddings -/

namespace StrictPresentation

structure Graph (n : Nat) where
  edge : Fin n → Fin n → Prop
  symm : ∀ i j, edge i j → edge j i
  loopless : ∀ i, ¬ edge i i

structure Emb {m n : Nat} (G : Graph m) (H : Graph n) where
  map : Fin m → Fin n
  injective : ∀ i j, map i = map j → i = j
  induced : ∀ i j, G.edge i j ↔ H.edge (map i) (map j)

def Emb.thenEmb {a b c : Nat} {F : Graph a} {G : Graph b} {H : Graph c}
    (u : Emb F G) (v : Emb G H) : Emb F H where
  map i := v.map (u.map i)
  injective := fun i j h => u.injective i j (v.injective _ _ h)
  induced := fun i j => (u.induced i j).trans (v.induced _ _)

structure Arrow where
  lo : Nat
  hi : Nat
  source : Graph lo
  target : Graph hi
  map : Emb source target
  strict : lo < hi

def Arrow.ofEmb {a b : Nat} {F : Graph a} {H : Graph b} (u : Emb F H) (h : a < b) :
    Arrow := ⟨a, b, F, H, u, h⟩

def Arrow.length (f : Arrow) : Nat := f.hi - f.lo

theorem Arrow.length_pos (f : Arrow) : 0 < f.length :=
  Nat.sub_pos_of_lt f.strict

inductive Generator where
  | arrow (f : Arrow)
  | error (n : Nat) (positive : 0 < n)

def Generator.weight : Generator → Nat
  | .arrow f => f.length
  | .error n _ => n

theorem Generator.weight_pos (g : Generator) : 0 < g.weight := by
  cases g with
  | arrow f => exact f.length_pos
  | error n h => exact h

abbrev Word := List Generator

/-- Disjoint intervals with a genuine gap have no relation merging them. -/
inductive Rule : Word → Word → Prop where
  | swap (g h : Generator) : Rule [g, h] [h, g]
  | compose {a b c : Nat} {F : Graph a} {U : Graph b} {H : Graph c}
      (u : Emb F U) (v : Emb U H) (hu : a < b) (hv : b < c) :
      Rule [.arrow (.ofEmb u hu), .arrow (.ofEmb v hv)]
        [.arrow (.ofEmb (u.thenEmb v) (Nat.lt_trans hu hv))]
  | mismatch {a b c : Nat} {F : Graph a} {U V : Graph b} {H : Graph c}
      (u : Emb F U) (v : Emb V H) (hu : a < b) (hv : b < c) (hne : U ≠ V) :
      Rule [.arrow (.ofEmb u hu), .arrow (.ofEmb v hv)] [.error (c-a) (by omega)]
  | overlap (f g : Arrow) (hl : f.lo < g.hi) (hr : g.lo < f.hi) :
      Rule [.arrow f, .arrow g]
        [.error (f.length + g.length) (Nat.add_pos_left f.length_pos _)]
  | errorArrow (n : Nat) (hn : 0 < n) (f : Arrow) :
      Rule [.error n hn, .arrow f] [.error (n + f.length) (Nat.add_pos_left hn _)]
  | errorError (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
      Rule [.error m hm, .error n hn] [.error (m+n) (Nat.add_pos_left hm _)]

/-- The least equivalence relation that contains the defining equations
and is closed under appending the same word on either side. -/
inductive Related : Word → Word → Prop where
  | refl (l : Word) : Related l l
  | symm {l r} : Related l r → Related r l
  | trans {l m r} : Related l m → Related m r → Related l r
  | rule {l r} : Rule l r → Related l r
  | prepend (w : Word) {l r} : Related l r → Related (w ++ l) (w ++ r)
  | append (w : Word) {l r} : Related l r → Related (l ++ w) (r ++ w)

theorem invariant_of_rules (p : Word → Prop)
    (h : ∀ l r, Rule l r → ∀ pre post : Word, p (pre ++ l ++ post) ↔ p (pre ++ r ++ post))
    {l r : Word} (e : Related l r) : p l ↔ p r := by
  have context : ∀ pre post : Word, p (pre ++ l ++ post) ↔ p (pre ++ r ++ post) := by
    induction e with
    | refl _ => exact fun _ _ => Iff.rfl
    | symm _ ih => exact fun _ _ => (ih _ _).symm
    | trans _ _ ih₁ ih₂ => exact fun _ _ => (ih₁ _ _).trans (ih₂ _ _)
    | rule hr => exact h _ _ hr
    | prepend w _ ih =>
      intro pre post
      simpa only [List.append_assoc] using ih (pre ++ w) post
    | append w _ ih =>
      intro pre post
      simpa only [List.append_assoc] using ih pre (w ++ post)
  simpa using context [] []

def wordSetoid : Setoid Word where
  r := Related
  iseqv := ⟨Related.refl, Related.symm, Related.trans⟩

abbrev Presented := Quotient wordSetoid
def ofWord (w : Word) : Presented := Quotient.mk _ w

theorem ofWord_eq_iff {l r : Word} : ofWord l = ofWord r ↔ Related l r :=
  ⟨Quotient.exact, Quotient.sound (s := wordSetoid)⟩

instance : Zero Presented := ⟨ofWord []⟩
instance : Add Presented where
  add x y := Quotient.liftOn₂ x y (fun l r => ofWord (l ++ r))
    (fun _ r s _ hl hr => ofWord_eq_iff.mpr ((Related.append r hl).trans (Related.prepend s hr)))

def label (f : Arrow) : Presented := ofWord [.arrow f]
def error (n : Nat) (hn : 0 < n) : Presented := ofWord [.error n hn]

theorem ofWord_append (l r : Word) : ofWord (l ++ r) = ofWord l + ofWord r := rfl

theorem add_assoc (x y z : Presented) : (x + y) + z = x + (y + z) := by
  refine Quotient.inductionOn₃ x y z (fun l r s => ?_)
  exact congrArg ofWord (List.append_assoc l r s)

theorem zero_add (x : Presented) : 0 + x = x := by
  exact Quotient.inductionOn x (fun _ => rfl)

theorem add_zero (x : Presented) : x + 0 = x := by
  exact Quotient.inductionOn x (fun l => congrArg ofWord (List.append_nil l))

private theorem moveLast (g : Generator) (l : Word) : Related (g :: l) (l ++ [g]) := by
  induction l with
  | nil => exact .refl _
  | cons h t ih =>
    exact (Related.append t (.rule (.swap g h))).trans (.prepend [h] ih)

theorem add_comm (x y : Presented) : x + y = y + x := by
  refine Quotient.inductionOn₂ x y (fun l r => ofWord_eq_iff.mpr ?_)
  induction l with
  | nil => rw [List.nil_append, List.append_nil]; exact .refl _
  | cons g t ih =>
    exact (Related.prepend [g] ih).trans
      (by simpa [List.append_assoc] using Related.append t (moveLast g r))

theorem label_compose {a b c : Nat} {F : Graph a} {U : Graph b} {H : Graph c}
    (u : Emb F U) (v : Emb U H) (hu : a < b) (hv : b < c) :
    label (.ofEmb u hu) + label (.ofEmb v hv) =
    label (.ofEmb (u.thenEmb v) (Nat.lt_trans hu hv)) :=
  ofWord_eq_iff.mpr (.rule (.compose u v hu hv))

theorem label_mismatch {a b c : Nat} {F : Graph a} {U V : Graph b} {H : Graph c}
    (u : Emb F U) (v : Emb V H) (hu : a < b) (hv : b < c) (hne : U ≠ V) :
    label (.ofEmb u hu) + label (.ofEmb v hv) = error (c-a) (by omega) :=
  ofWord_eq_iff.mpr (.rule (.mismatch u v hu hv hne))

theorem label_overlap (f g : Arrow) (hl : f.lo < g.hi) (hr : g.lo < f.hi) :
    label f + label g = error (f.length + g.length) (Nat.add_pos_left f.length_pos _) :=
  ofWord_eq_iff.mpr (.rule (.overlap f g hl hr))

theorem error_add_label (n : Nat) (hn : 0 < n) (f : Arrow) :
    error n hn + label f = error (n + f.length) (Nat.add_pos_left hn _) :=
  ofWord_eq_iff.mpr (.rule (.errorArrow n hn f))

theorem error_add_error (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    error m hm + error n hn = error (m+n) (Nat.add_pos_left hm _) :=
  ofWord_eq_iff.mpr (.rule (.errorError m n hm hn))

def wordDegree : Word → Nat
  | [] => 0
  | g :: t => g.weight + wordDegree t

theorem wordDegree_append (l r : Word) : wordDegree (l ++ r) = wordDegree l + wordDegree r := by
  induction l with
  | nil => simp [wordDegree]
  | cons g t ih => simp [wordDegree, ih, Nat.add_assoc]

theorem wordDegree_rule {l r : Word} (e : Rule l r) : wordDegree l = wordDegree r := by
  cases e <;> simp [wordDegree, Generator.weight, Arrow.length, Arrow.ofEmb] <;> omega

theorem wordDegree_related {l r : Word} (e : Related l r) : wordDegree l = wordDegree r := by
  induction e with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rule h => exact wordDegree_rule h
  | prepend _ _ ih => simp only [wordDegree_append, ih]
  | append _ _ ih => simp only [wordDegree_append, ih]

def degree : Presented → Nat := Quotient.lift wordDegree (fun _ _ => wordDegree_related)

theorem degree_add (x y : Presented) : degree (x + y) = degree x + degree y :=
  Quotient.inductionOn₂ x y wordDegree_append

theorem degree_zero : degree 0 = 0 := rfl
theorem degree_label (f : Arrow) : degree (label f) = f.length := Nat.add_zero _
theorem degree_error (n : Nat) (hn : 0 < n) : degree (error n hn) = n := Nat.add_zero _

theorem eq_zero_iff_degree_zero (x : Presented) : x = 0 ↔ degree x = 0 := by
  constructor
  · rintro rfl
    rfl
  · refine Quotient.inductionOn x (fun w => ?_)
    cases w with
    | nil => exact fun _ => rfl
    | cons g t =>
      intro h
      change g.weight + wordDegree t = 0 at h
      have hp := g.weight_pos
      omega

theorem label_ne_zero (f : Arrow) : label f ≠ 0 := by
  intro h
  have z := (eq_zero_iff_degree_zero _).mp h
  rw [degree_label] at z
  exact (Nat.ne_of_gt f.length_pos) z

theorem conical (x y : Presented) (h : x + y = 0) : x = 0 ∧ y = 0 := by
  have d := (eq_zero_iff_degree_zero _).mp h
  rw [degree_add] at d
  exact ⟨(eq_zero_iff_degree_zero _).mpr (by omega), (eq_zero_iff_degree_zero _).mpr (by omega)⟩

end StrictPresentation

namespace StrictPresentation

/-! Explicit numerical codes for finite graphs, embeddings and finite words.
The quotient map sends the countable family of words onto the monoid. -/

private def pair : Nat → Nat → Nat
  | 0, b => 2 * b + 1
  | a + 1, b => 2 * pair a b + 2

private theorem pair_pos (a b : Nat) : 0 < pair a b := by cases a <;> simp [pair] <;> omega

private theorem pair_inj {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d := by
  induction a generalizing c with
  | zero => cases c <;> simp [pair] at h <;> omega
  | succ a ih =>
    cases c with
    | zero => simp [pair] at h; omega
    | succ c =>
      have hh : pair a b = pair c d := by simp [pair] at h; omega
      obtain ⟨rfl, rfl⟩ := ih hh
      exact ⟨rfl, rfl⟩

def tupleCode : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _+1, f => pair (f 0) (tupleCode (fun i => f i.succ))

theorem tupleCode_inj {n : Nat} {f g : Fin n → Nat} (h : tupleCode f = tupleCode g) :
    f = g := by
  induction n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨hz, hs⟩ := pair_inj h
    have tail : (fun i : Fin n => f i.succ) = (fun i => g i.succ) := ih hs
    exact funext (Fin.cases hz (fun i => congrFun tail i))

noncomputable def graphCode {n : Nat} (G : Graph n) : Nat := by
  classical
  exact tupleCode (fun i => tupleCode (fun j => if G.edge i j then 1 else 0))

theorem graphCode_inj {n : Nat} {G H : Graph n} (h : graphCode G = graphCode H) : G = H := by
  classical
  have hEdge : G.edge = H.edge := by
    funext i j
    apply propext
    have hh := congrFun (tupleCode_inj (congrFun (tupleCode_inj h) i)) j
    by_cases a : G.edge i j <;> by_cases b : H.edge i j <;> simp_all
  cases G
  cases H
  cases hEdge
  rfl

private def mapCode {m n : Nat} {G : Graph m} {H : Graph n} (u : Emb G H) : Nat :=
  tupleCode (fun i => (u.map i).val)

private theorem mapCode_inj {m n : Nat} {G : Graph m} {H : Graph n} {u v : Emb G H}
    (h : mapCode u = mapCode v) : u = v := by
  have he : u.map = v.map := funext (fun i => Fin.ext (congrFun (tupleCode_inj h) i))
  cases u
  cases v
  cases he
  rfl

noncomputable def arrowCode (f : Arrow) : Nat :=
  pair f.lo (pair f.hi (pair (graphCode f.source) (pair (graphCode f.target) (mapCode f.map))))

theorem arrowCode_inj {f g : Arrow} (h : arrowCode f = arrowCode g) : f = g := by
  obtain ⟨a,b,F,H,u,hu⟩ := f
  obtain ⟨c,d,K,L,v,hv⟩ := g
  obtain ⟨rfl,h⟩ := pair_inj h
  obtain ⟨rfl,h⟩ := pair_inj h
  obtain ⟨hs,h⟩ := pair_inj h
  obtain ⟨ht,hm⟩ := pair_inj h
  cases graphCode_inj hs
  cases graphCode_inj ht
  cases mapCode_inj hm
  rfl

private noncomputable def generatorCode : Generator → Nat
  | .arrow f => 2 * arrowCode f
  | .error n _ => 2 * n + 1

private theorem generatorCode_inj {u v : Generator} (h : generatorCode u = generatorCode v) :
    u = v := by
  cases u <;> cases v <;> simp [generatorCode] at h ⊢
  · apply arrowCode_inj
    omega
  all_goals omega

private noncomputable def wordCode : Word → Nat
  | [] => 0
  | g :: t => pair (generatorCode g) (wordCode t)

private theorem wordCode_inj {l r : Word} (h : wordCode l = wordCode r) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons g t => exact False.elim ((Nat.ne_of_gt (pair_pos _ _)) h.symm)
  | cons g t ih =>
    cases r with
    | nil => exact False.elim ((Nat.ne_of_gt (pair_pos _ _)) h)
    | cons f s =>
      obtain ⟨hg, ht⟩ := pair_inj h
      cases generatorCode_inj hg
      cases ih ht
      rfl

/-- A surjection from the natural numbers, allowing repetitions of
different words representing the same presented element. -/
noncomputable def enumerate (n : Nat) : Presented := by
  classical
  exact if h : ∃ w, wordCode w = n then ofWord (Classical.choose h) else 0

theorem enumerate_surjective (x : Presented) : ∃ n, enumerate n = x := by
  classical
  refine Quotient.inductionOn x (fun w => ?_)
  have h : ∃ v, wordCode v = wordCode w := ⟨w, rfl⟩
  exact ⟨wordCode w, by
    unfold enumerate
    rw [dite_eq_left h, wordCode_inj (Classical.choose_spec h)]
    rfl⟩

end StrictPresentation

/-! ## Detecting overlaps, boundaries and actual labeled maps -/

namespace StrictPresentation.Detection

def bit (lo hi t : Nat) : Nat := if lo ≤ t ∧ t < hi then 1 else 0

def weightAt (t : Nat) : Generator → Nat
  | .arrow f => bit f.lo f.hi t
  | .error _ _ => 0

def countAt (t : Nat) : Word → Nat
  | [] => 0
  | g :: w => weightAt t g + countAt t w

theorem count_append (t : Nat) (u v : Word) :
    countAt t (u++v) = countAt t u + countAt t v := by
  induction u with
  | nil => simp [countAt]
  | cons g w ih => simp [countAt, ih, Nat.add_assoc]

theorem weight_le {g : Generator} {w : Word} (hg : g ∈ w) (t : Nat) :
    weightAt t g ≤ countAt t w := by
  induction w with
  | nil => simp at hg
  | cons a w ih =>
    rcases List.mem_cons.mp hg with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem split_bit (a b c t : Nat) (hu : a < b) (hv : b < c) :
    bit a b t + bit b c t = bit a c t := by
  unfold bit
  split <;> split <;> split <;> omega

/-- The graph and a coloring of its vertices at a boundary. -/
structure Mark where
  object : (n : Nat) × Graph n
  color : Nat → Nat

structure Probe where
  lo : Nat
  hi : Nat
  observe : Mark → Mark → Prop

def fits (P : Probe) (s : Nat → Mark) : Generator → Prop
  | .error _ _ => False
  | .arrow f =>
    P.lo ≤ f.lo ∧ f.hi ≤ P.hi ∧
    (s f.lo).object = ⟨f.lo, f.source⟩ ∧ (s f.hi).object = ⟨f.hi, f.target⟩ ∧
    ∀ i : Fin f.lo, (s f.lo).color i.val = (s f.hi).color (f.map.map i).val

def accept (P : Probe) (s : Nat → Mark) (w : Word) := ∀ g ∈ w, fits P s g

theorem accept_append (P : Probe) (s : Nat → Mark) (u v : Word) :
    accept P s (u++v) ↔ accept P s u ∧ accept P s v := by
  constructor
  · exact fun h => ⟨fun g hg => h g (List.mem_append_left _ hg),
      fun g hg => h g (List.mem_append_right _ hg)⟩
  · rintro ⟨hu,hv⟩ g hg
    exact (List.mem_append.mp hg).elim (hu g) (hv g)

theorem accept_pair (P : Probe) (s : Nat → Mark) (g h : Generator) :
    accept P s [g,h] ↔ fits P s g ∧ fits P s h := by simp [accept]

theorem accept_one (P : Probe) (s : Nat → Mark) (g : Generator) :
    accept P s [g] ↔ fits P s g := by simp [accept]

def test (P : Probe) (w : Word) :=
  (∀ t, countAt t w ≤ 1) ∧ ∃ s, P.observe (s P.lo) (s P.hi) ∧ accept P s w

private def contextTest (P : Probe) (ctx w : Word) :=
  (∀ t, countAt t ctx + countAt t w ≤ 1) ∧
    ∃ s, P.observe (s P.lo) (s P.hi) ∧ accept P s ctx ∧ accept P s w

private theorem contextual (P : Probe) (pre w post : Word) :
    test P (pre++w++post) ↔ contextTest P (pre++post) w := by
  simp only [test, contextTest, count_append, accept_append]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, and_assoc, and_left_comm, and_comm]

private theorem no_error (P : Probe) (ctx : Word) (n : Nat) (h : 0<n) :
    ¬ contextTest P ctx [.error n h] := by
  rintro ⟨_, s, _, _, hh⟩
  exact (accept_one ..).mp hh

private theorem split_possible {a b c : Nat} {F : Graph a} {U : Graph b} {H : Graph c}
    (P : Probe) (ctx : Word) (u : Emb F U) (v : Emb U H) (hu : a < b) (hv : b < c)
    (s : Nat → Mark) (hc : ∀ t, countAt t ctx + bit a c t ≤ 1)
    (ho : P.observe (s P.lo) (s P.hi)) (hctx : accept P s ctx)
    (h : fits P s (.arrow (.ofEmb (u.thenEmb v) (Nat.lt_trans hu hv)))) :
    ∃ s', P.observe (s' P.lo) (s' P.hi) ∧ accept P s' ctx ∧
      fits P s' (.arrow (.ofEmb u hu)) ∧ fits P s' (.arrow (.ofEmb v hv)) := by
  rcases h with ⟨hl,hr,hf,hh,hmap⟩
  change P.lo ≤ a at hl
  change c ≤ P.hi at hr
  let mark : Mark := ⟨⟨b,U⟩, fun j => if hj : j < b then (s c).color (v.map ⟨j,hj⟩).val else 0⟩
  let s' := fun n => if n = b then mark else s n
  have off {i : Nat} (h : i ≠ b) : s' i = s i := ite_eq_right h
  have onB : s' b = mark := ite_eq_left rfl
  refine ⟨s', ?_, ?_, ?_, ?_⟩
  · rw [off (i := P.lo) (by omega), off (i := P.hi) (by omega)]
    exact ho
  · intro g hg
    have old := hctx g hg
    cases g with
    | error n h => exact old
    | arrow f =>
      have disjoint (t) (hx : f.lo ≤ t ∧ t < f.hi) (hy : a ≤ t ∧ t < c) : False := by
        have cnt := hc t
        have pos := weight_le hg t
        simp [weightAt, bit, hx, hy] at cnt pos
        omega
      have fin := f.strict
      have h1 : f.lo ≠ b := by
        intro e
        exact disjoint b (by omega) (by omega)
      have h2 : f.hi ≠ b := by
        intro e
        exact disjoint (b-1) (by omega) (by omega)
      simpa only [fits, off h1, off h2] using old
  · change P.lo ≤ a ∧ b ≤ P.hi ∧ (s' a).object = _ ∧ (s' b).object = _ ∧ _
    rw [off (i := a) (by omega), onB]
    refine ⟨hl, by omega, hf, rfl, ?_⟩
    intro i
    change (s' a).color i.val = (s' b).color (u.map i).val
    rw [off (i := a) (by omega), onB]
    simp only [mark, dite_eq_left (u.map i).isLt]
    exact hmap i
  · change P.lo ≤ b ∧ c ≤ P.hi ∧ (s' b).object = _ ∧ (s' c).object = _ ∧ _
    rw [onB, off (i := c) (by omega)]
    refine ⟨by omega, hr, rfl, hh, ?_⟩
    intro i
    change (s' b).color i.val = (s' c).color (v.map i).val
    rw [onB, off (i := c) (by omega)]
    have hi : i.val < b := i.isLt
    simp only [mark, dite_eq_left hi]
    rfl

private theorem context_rule (P : Probe) (ctx : Word) {l r : Word} (h : Rule l r) :
    contextTest P ctx l ↔ contextTest P ctx r := by
  cases h with
  | swap g h =>
    simp only [contextTest, countAt, accept_pair, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc, and_comm, and_assoc]
  | @compose a b c F U H u v hu hv =>
    simp only [contextTest, countAt, weightAt, Arrow.ofEmb, Nat.add_zero,
      split_bit a b c _ hu hv, accept_one, accept_pair]
    constructor
    · rintro ⟨hc,s,ho,hctx,hl,hr⟩
      refine ⟨hc,s,ho,hctx,hl.1,hr.2.1,hl.2.2.1,hr.2.2.2.1,?_⟩
      exact fun i => (hl.2.2.2.2 i).trans (hr.2.2.2.2 (u.map i))
    · rintro ⟨hc,s,ho,hctx,huv⟩
      exact ⟨hc,split_possible P ctx u v hu hv s hc ho hctx huv⟩
  | @mismatch a b c F U V H u v hu hv hne =>
    apply iff_of_false _ (no_error P ctx _ _)
    rintro ⟨_,s,_,_,h⟩
    obtain ⟨p,q⟩ := (accept_pair ..).mp h
    have he : (Sigma.mk b U : (n : Nat) × Graph n) = ⟨b,V⟩ := p.2.2.2.1.symm.trans q.2.2.1
    apply hne
    cases he
    rfl
  | overlap f g hl hr =>
    apply iff_of_false _ (no_error P ctx _ _)
    rintro ⟨hc,_⟩
    let t := max f.lo g.lo
    have hf : f.lo ≤ t ∧ t < f.hi := by dsimp [t]; have := f.strict; omega
    have hg : g.lo ≤ t ∧ t < g.hi := by dsimp [t]; have := g.strict; omega
    have h := hc t
    simp [countAt,weightAt,bit,hf,hg] at h
  | errorArrow n hn f =>
    apply iff_of_false _ (no_error P ctx _ _)
    rintro ⟨_,s,_,_,h⟩
    exact ((accept_pair ..).mp h).1
  | errorError m n hm hn =>
    apply iff_of_false _ (no_error P ctx _ _)
    rintro ⟨_,s,_,_,h⟩
    exact ((accept_pair ..).mp h).1

theorem test_invariant (P : Probe) {l r : Word} (h : Related l r) : test P l ↔ test P r :=
  invariant_of_rules _ (fun l r hr pre post =>
    (contextual P pre l post).trans ((context_rule P _ hr).trans (contextual P pre r post).symm)) h

def probe (f : Arrow) : Probe where
  lo := f.lo
  hi := f.hi
  observe l r := l.object = ⟨f.lo,f.source⟩ ∧ r.object = ⟨f.hi,f.target⟩ ∧
    (∀ i : Fin f.lo, l.color i.val = (f.map.map i).val) ∧ (∀ j, r.color j = j)

private theorem accepts_self (f : Arrow) : test (probe f) [.arrow f] := by
  let left : Mark := ⟨⟨f.lo,f.source⟩, fun i =>
    if h : i < f.lo then (f.map.map ⟨i,h⟩).val else 0⟩
  let right : Mark := ⟨⟨f.hi,f.target⟩,id⟩
  let s := fun n => if n = f.lo then left else right
  have hl : s f.lo = left := ite_eq_left rfl
  have hr : s f.hi = right := ite_eq_right (Nat.ne_of_gt f.strict)
  have hc (i : Fin f.lo) : left.color i.val = (f.map.map i).val := by
    simp [left, i.isLt]
  refine ⟨?_, s, ?_, ?_⟩
  · intro t
    simp only [countAt, Nat.add_zero, weightAt, bit]
    split <;> decide
  · change (s f.lo).object = _ ∧ (s f.hi).object = _ ∧ _ ∧ _
    simpa only [probe, hl, hr] using
      (show left.object = ⟨f.lo,f.source⟩ ∧ right.object = ⟨f.hi,f.target⟩ ∧
        (∀ i : Fin f.lo, left.color i.val = (f.map.map i).val) ∧ (∀ j, right.color j = j)
        from ⟨rfl,rfl,hc,fun _ => rfl⟩)
  · apply (accept_one ..).mpr
    exact ⟨Nat.le_refl _,Nat.le_refl _,congrArg Mark.object hl,congrArg Mark.object hr,
      fun i => by rw [hl,hr]; exact hc i⟩

/-- A tiling specifies the common labeled graph at each occupied boundary
    and covers exactly the slots in [a,b), each once. -/
structure Tiling (world : Nat → (n : Nat) × Graph n) (a b : Nat) (w : Word) : Prop where
  coverage : ∀ t, countAt t w = bit a b t
  valid : ∀ g ∈ w, match g with
    | .error _ _ => False
    | .arrow f => a ≤ f.lo ∧ f.hi ≤ b ∧ world f.lo = ⟨f.lo,f.source⟩ ∧
        world f.hi = ⟨f.hi,f.target⟩

private theorem rule_count (P : Probe) (ctx : Word) {l r : Word} (e : Rule l r)
    (ok : contextTest P ctx l) (t : Nat) : countAt t l = countAt t r := by
  have ok' := (context_rule P ctx e).mp ok
  cases e with
  | swap g h => simp [countAt, Nat.add_comm]
  | compose u v hu hv =>
    simpa only [countAt, weightAt, Arrow.ofEmb, Nat.add_zero] using split_bit _ _ _ t hu hv
  | mismatch => exact (no_error P ctx _ _ ok').elim
  | overlap => exact (no_error P ctx _ _ ok').elim
  | errorArrow => exact (no_error P ctx _ _ ok').elim
  | errorError => exact (no_error P ctx _ _ ok').elim

/-- Successful tests preserve exact slot counts in every equivalent word. -/
theorem count_of_related (P : Probe) {l r : Word} (he : Related l r)
    (h : test P l) (t : Nat) : countAt t l = countAt t r := by
  let fixed := countAt t l
  have inv (v w : Word) (rel : Rule v w) (pre post : Word) :
      (test P (pre++v++post) ∧ countAt t (pre++v++post) = fixed) ↔
      (test P (pre++w++post) ∧ countAt t (pre++w++post) = fixed) := by
    have ht := (contextual P pre v post).trans
      ((context_rule P _ rel).trans (contextual P pre w post).symm)
    constructor
    · rintro ⟨hs,hc⟩
      have eq := rule_count P _ rel ((contextual P pre v post).mp hs) t
      exact ⟨ht.mp hs, by simpa only [count_append,eq] using hc⟩
    · rintro ⟨hs,hc⟩
      have ok := ht.mpr hs
      have eq := rule_count P _ rel ((contextual P pre v post).mp ok) t
      exact ⟨ok, by simpa only [count_append,eq] using hc⟩
  have res := (invariant_of_rules (fun w => test P w ∧ countAt t w = fixed) inv he).mp ⟨h,rfl⟩
  exact res.2.symm

/-- Removing an initial arrow from a longer single arrow leaves a genuine
    tiling of the difference interval, with the forced endpoint graph types. -/
theorem remainder_tiling {a b c : Nat} {F : Graph a} {U : Graph b} {H : Graph c}
    (u : Emb F U) (v : Emb F H) (hu : a < b) (hv : b < c) (w : Word)
    (eq : label (.ofEmb v (Nat.lt_trans hu hv)) = label (.ofEmb u hu) + ofWord w) :
    ∃ world : Nat → (n : Nat) × Graph n, world b = ⟨b,U⟩ ∧ world c = ⟨c,H⟩ ∧
      Tiling world b c w := by
  let f := Arrow.ofEmb v (Nat.lt_trans hu hv)
  let g := Arrow.ofEmb u hu
  have rel : Related [.arrow f] (.arrow g :: w) := ofWord_eq_iff.mp eq
  have ok := accepts_self f
  obtain ⟨_,s,obs,accepts⟩ := (test_invariant _ rel).mp ok
  have first := accepts _ (List.Mem.head _)
  refine ⟨fun i => (s i).object, first.2.2.2.1, obs.2.1, ?_⟩
  have coverage (t : Nat) : countAt t w = bit b c t := by
    have he := count_of_related _ rel ok t
    change bit a c t + 0 = bit a b t + countAt t w at he
    have sp := split_bit a b c t hu hv
    omega
  refine ⟨coverage, ?_⟩
  intro q hq
  have good := accepts q (List.mem_cons_of_mem _ hq)
  cases q with
  | error n hn => exact good
  | arrow j =>
    have inc := weight_le hq j.lo
    rw [coverage] at inc
    have hlt := j.strict
    have hlow : b ≤ j.lo := by
      by_cases h : b ≤ j.lo
      · exact h
      · simp [weightAt,bit,hlt,h] at inc
    exact ⟨hlow,good.2.1,good.2.2.1,good.2.2.2.1⟩

/-- A non-error generator dividing a single arrow must be supported inside
    that arrow. This rules out every far-out summand of a finite prefix. -/
theorem divisor_bounds {f g : Arrow} (z : Presented) :
    label f = label g + z → f.lo ≤ g.lo ∧ g.hi ≤ f.hi := by
  refine Quotient.inductionOn z (fun w h => ?_)
  have eq : Related [.arrow f] (.arrow g :: w) := ofWord_eq_iff.mp h
  obtain ⟨_,s,_,hw⟩ := (test_invariant _ eq).mp (accepts_self f)
  have hg := hw (.arrow g) (List.Mem.head _)
  exact ⟨hg.1,hg.2.1⟩

/-- No error divides a single arrow in the strict presentation. -/
theorem error_not_divisor (f : Arrow) (n : Nat) (hn : 0 < n) (z : Presented) :
    label f ≠ error n hn + z := by
  refine Quotient.inductionOn z (fun w h => ?_)
  have eq : Related [.arrow f] (.error n hn :: w) := ofWord_eq_iff.mp h
  obtain ⟨_,s,_,hw⟩ := (test_invariant _ eq).mp (accepts_self f)
  exact hw (.error n hn) (List.Mem.head _)

/-- Equal single-arrow labels have identical endpoints, labeled graphs,
    and vertex maps. This concerns the repaired positive-length presentation. -/
theorem label_injective (f g : Arrow) (he : label f = label g) : f = g := by
  have h₁ := divisor_bounds 0 (he.trans (add_zero _).symm)
  have h₂ := divisor_bounds 0 (he.symm.trans (add_zero _).symm)
  obtain ⟨a,b,F,H,u,hu⟩ := f
  obtain ⟨a',b',F',H',v,hv⟩ := g
  change a ≤ a' ∧ b' ≤ b at h₁
  change a' ≤ a ∧ b ≤ b' at h₂
  have ha : a = a' := by omega
  have hb : b = b' := by omega
  subst a'
  subst b'
  let f := Arrow.ofEmb u hu
  let g := Arrow.ofEmb v hv
  have eq : Related [.arrow f] [.arrow g] := ofWord_eq_iff.mp he
  obtain ⟨_,s,observed,ok⟩ := (test_invariant _ eq).mp (accepts_self f)
  have hvfit := (accept_one ..).mp ok
  have leq : (Sigma.mk a F : (n : Nat) × Graph n) = ⟨a,F'⟩ :=
    observed.1.symm.trans hvfit.2.2.1
  have req : (Sigma.mk b H : (n : Nat) × Graph n) = ⟨b,H'⟩ :=
    observed.2.1.symm.trans hvfit.2.2.2.1
  have hF : F = F' := by cases leq; rfl
  have hH : H = H' := by cases req; rfl
  subst F'
  subst H'
  have hm (i : Fin a) : u.map i = v.map i := Fin.ext
    ((observed.2.2.1 i).symm.trans ((hvfit.2.2.2.2 i).trans (observed.2.2.2 _)))
  have huv : u = v := by
    cases u
    cases v
    cases funext hm
    rfl
  cases huv
  rfl

end StrictPresentation.Detection

/-! ## Reading a contiguous sequence of intervals -/

namespace StrictPresentation.Detection

private theorem located (t : Nat) (w : Word) (h : 0 < countAt t w) :
    ∃ g ∈ w, 0 < weightAt t g := by
  induction w with
  | nil => simp [countAt] at h
  | cons g w ih =>
    by_cases hg : 0 < weightAt t g
    · exact ⟨g, List.Mem.head _, hg⟩
    · obtain ⟨v,hv,hn⟩ := ih (by simp [countAt] at h; omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, hn⟩

private theorem sameGraph {n} {F G : Graph n}
    (h : (⟨n,F⟩ : (m : Nat) × Graph m) = ⟨n,G⟩) : F = G := by cases h; rfl

private theorem two_bits (a b c t : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    bit a b t + bit b c t = bit a c t := by
  unfold bit
  split <;> split <;> split <;> omega

/-- Read a word tiling [a,b) from the left. At each occupied slot there is
    precisely one possible next interval. Its endpoint graph is the source
    for the remaining tiling. This proves existence of the composite as an
    actual labeled embedding even when the word was originally unordered. -/
theorem compress_tiling (world : Nat → (n : Nat) × Graph n) {a b : Nat}
    (F : Graph a) (T : Graph b) (hf : world a = ⟨a,F⟩) (ht : world b = ⟨b,T⟩)
    (hab : a < b) (w : Word) (tile : Tiling world a b w) :
    ∃ f : Emb F T, ofWord w = label (.ofEmb f hab) := by
  have count := tile.coverage a
  obtain ⟨g,hg,hpos⟩ := located a w (by rw [count]; simp [bit,hab])
  obtain ⟨pre,post,hword⟩ := List.append_of_mem hg
  have hvalid := tile.valid g hg
  cases g with
  | error _ _ => exact hvalid.elim
  | arrow first =>
    obtain ⟨lo,mid,G,U,u,hu⟩ := first
    change a ≤ lo ∧ mid ≤ b ∧ world lo = ⟨lo,G⟩ ∧ world mid = ⟨mid,U⟩ at hvalid
    change 0 < bit lo mid a at hpos
    have eqLo : lo = a := by
      unfold bit at hpos
      split at hpos <;> omega
    subst lo
    have eqG := sameGraph (hf.symm.trans hvalid.2.2.1)
    subst G
    let remn := pre ++ post
    have formula (t : Nat) : bit a mid t + countAt t remn = bit a b t := by
      have e := tile.coverage t
      rw [hword] at e
      simpa only [remn, count_append, countAt, weightAt, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using e
    have restCoverage (t : Nat) : countAt t remn = bit mid b t := by
      have h := formula t
      have u' := two_bits a mid b t (Nat.le_of_lt hu) hvalid.2.1
      omega
    have rest : Tiling world mid b remn := by
      refine ⟨restCoverage, ?_⟩
      intro v hv
      have old : v ∈ w := by
        rw [hword]
        rcases List.mem_append.mp hv with hp | hp
        · exact List.mem_append_left _ hp
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
      have h := tile.valid v old
      cases v with
      | error _ _ => exact h
      | arrow e =>
        have hle := weight_le hv e.lo
        have he := e.strict
        rw [restCoverage] at hle
        change bit e.lo e.hi e.lo ≤ bit mid b e.lo at hle
        have next : mid ≤ e.lo := by
          by_cases good : mid ≤ e.lo
          · exact good
          · simp [bit,he,good] at hle
        exact ⟨next,h.2⟩
    have whole : ofWord w = label (.ofEmb u hu) + ofWord remn := by
      rw [hword]
      change ofWord pre + (label (.ofEmb u hu) + ofWord post) =
        label (.ofEmb u hu) + (ofWord pre + ofWord post)
      rw [← add_assoc, add_comm (ofWord pre), add_assoc]
    have hstop := hvalid.2.1
    rcases Nat.eq_or_lt_of_le hstop with e | more
    · subst mid
      have eT := sameGraph (hvalid.2.2.2.symm.trans ht)
      subst U
      have empty : remn = [] := by
        cases e : remn with
        | nil => rfl
        | cons g l =>
          have z := rest.valid g (by rw [e]; exact List.Mem.head _)
          cases g with
          | error _ _ => exact z.elim
          | arrow v =>
            have h₁ := z.1
            have h₂ := z.2.1
            have h₃ := v.strict
            omega
      exact ⟨u, (by simpa only [empty, show ofWord [] = 0 from rfl, add_zero] using whole)⟩
    · obtain ⟨v,hv⟩ := compress_tiling world U T hvalid.2.2.2 ht more remn rest
      exact ⟨u.thenEmb v, whole.trans ((congrArg _ hv).trans (label_compose u v hu more))⟩
termination_by w.length
decreasing_by simp [hword]

end StrictPresentation.Detection

namespace StrictPresentation.Detection

/-- Subtracting a strict initial embedding from a strictly longer one
    recovers an actual finite induced embedding, including its composite. -/
theorem recover_remainder {a b c : Nat} {F : Graph a} {U : Graph b} {H : Graph c}
    (u : Emb F U) (v : Emb F H) (hu : a < b) (hv : b < c) (z : Presented)
    (h : label (.ofEmb u hu) + z = label (.ofEmb v (Nat.lt_trans hu hv))) :
    ∃ r : Emb U H, z = label (.ofEmb r hv) ∧ u.thenEmb r = v := by
  revert h
  refine Quotient.inductionOn z (fun w h => ?_)
  obtain ⟨world,hb,hc,tile⟩ := remainder_tiling u v hu hv w h.symm
  obtain ⟨r,hr⟩ := compress_tiling world U H hb hc hv w tile
  refine ⟨r,hr,?_⟩
  have eq : label (.ofEmb (u.thenEmb r) (Nat.lt_trans hu hv)) =
      label (.ofEmb v (Nat.lt_trans hu hv)) :=
    (label_compose u r hu hv).symm.trans ((congrArg (fun y => label (.ofEmb u hu) + y) hr.symm).trans h)
  have he := label_injective _ _ eq
  change Arrow.mk a c F H (u.thenEmb r) _ = Arrow.mk a c F H v _ at he
  cases he
  rfl

end StrictPresentation.Detection

namespace StrictPresentation.Detection

/-- Read the part of a valid word strictly to the left of an unoccupied
unit slot. All generators to its right contribute the identity. -/
private def leftAtom (cut : Nat) : Generator → Presented
  | .arrow f => if f.hi ≤ cut then label f else 0
  | .error _ _ => 0

private def leftValue (cut : Nat) : Word → Presented
  | [] => 0
  | g :: t => leftAtom cut g + leftValue cut t

private theorem leftValue_append (k : Nat) (l r : Word) :
    leftValue k (l ++ r) = leftValue k l + leftValue k r := by
  induction l with
  | nil => simp [leftValue, zero_add]
  | cons g t ih => simp [leftValue, ih, add_assoc]

private theorem localCut (cut : Nat) {l r : Word} (h : Rule l r)
    (P : Probe) (s : Nat → Mark) (vr : accept P s r) :
    countAt cut l = countAt cut r ∧
      (countAt cut l = 0 → leftValue cut l = leftValue cut r) := by
  cases h with
  | swap g h =>
    simp only [countAt, leftValue, add_zero, Nat.add_zero]
    exact ⟨Nat.add_comm _ _, fun _ => add_comm _ _⟩
  | @compose a b c F U H u v hu hv =>
    have cnt := split_bit a b c cut hu hv
    refine ⟨by simpa [countAt, weightAt, Arrow.ofEmb] using cnt, ?_⟩
    intro gap
    change bit a b cut + (bit b c cut + 0) = 0 at gap
    have outside : cut < a ∨ c ≤ cut := by
      have z : bit a c cut = 0 := by omega
      unfold bit at z
      split at z <;> omega
    have key := label_compose u v hu hv
    change (if b ≤ cut then label (.ofEmb u hu) else 0) +
      ((if c ≤ cut then label (.ofEmb v hv) else 0) + 0) =
      (if c ≤ cut then label (.ofEmb (u.thenEmb v) (Nat.lt_trans hu hv)) else 0) + 0
    rcases outside with before | after
    · have hb : ¬ b ≤ cut := by omega
      have hc : ¬ c ≤ cut := by omega
      simp only [ite_eq_right hb, ite_eq_right hc, zero_add]
    · have hb : b ≤ cut := by omega
      simpa only [ite_eq_left hb, ite_eq_left after, add_zero] using key
  | mismatch _ _ _ _ _ => exact False.elim (vr _ (List.Mem.head _))
  | overlap _ _ _ _ => exact False.elim (vr _ (List.Mem.head _))
  | errorArrow _ _ _ => exact False.elim (vr _ (List.Mem.head _))
  | errorError _ _ _ _ => exact False.elim (vr _ (List.Mem.head _))

private theorem unchanged_left (cut : Nat) (P : Probe) {l r : Word} (h : Related l r)
    (valid : test P l) (empty : countAt cut l = 0) : leftValue cut l = leftValue cut r := by
  let prop := fun w => test P w ∧ countAt cut w = 0 ∧ leftValue cut w = leftValue cut l
  have inv (a b : Word) (hr : Rule a b) (pre post : Word) :
      prop (pre ++ a ++ post) ↔ prop (pre ++ b ++ post) := by
    have moved := test_invariant P (Related.append post (Related.prepend pre (.rule hr)))
    have for_valid (vb : test P (pre ++ b ++ post)) :
        countAt cut a = countAt cut b ∧ (countAt cut a = 0 → leftValue cut a = leftValue cut b) := by
      obtain ⟨_, s, _, fitsAll⟩ := vb
      apply localCut cut hr P s
      exact fun g hg => fitsAll g (List.mem_append_left _ (List.mem_append_right pre hg))
    constructor
    · rintro ⟨va, ga, ea⟩
      have vb := moved.mp va
      obtain ⟨cn, ev⟩ := for_valid vb
      simp only [count_append] at ga
      have zeroA : countAt cut a = 0 := by omega
      refine ⟨vb, by simpa only [count_append, ← cn] using ga, ?_⟩
      simpa only [leftValue_append, ← ev zeroA] using ea
    · rintro ⟨vb, gb, eb⟩
      obtain ⟨cn, ev⟩ := for_valid vb
      simp only [count_append] at gb
      have zeroA : countAt cut a = 0 := by omega
      refine ⟨moved.mpr vb, by simpa only [count_append, cn] using gb, ?_⟩
      simpa only [leftValue_append, ev zeroA] using eb
  exact ((invariant_of_rules prop inv h).mp ⟨valid, empty, rfl⟩).2.2.symm

private theorem separated_test (f t : Arrow) (gap : f.hi < t.lo) :
    ∃ P : Probe, test P [.arrow f, .arrow t] := by
  let P : Probe := ⟨f.lo, t.hi, fun _ _ => True⟩
  let mark (a : Nat) (G : Graph a) : Mark := ⟨⟨a,G⟩, fun _ => 0⟩
  let s n := if n = f.lo then mark f.lo f.source
    else if n = f.hi then mark f.hi f.target
    else if n = t.lo then mark t.lo t.source else mark t.hi t.target
  have hf := f.strict
  have ht := t.strict
  have sf : s f.lo = mark f.lo f.source := by simp [s]
  have sf' : s f.hi = mark f.hi f.target := by simp [s, show f.hi ≠ f.lo by omega]
  have st : s t.lo = mark t.lo t.source := by
    simp [s, show t.lo ≠ f.lo by omega, show t.lo ≠ f.hi by omega]
  have st' : s t.hi = mark t.hi t.target := by
    simp [s, show t.hi ≠ f.lo by omega, show t.hi ≠ f.hi by omega, show t.hi ≠ t.lo by omega]
  refine ⟨P, ?_, s, trivial, (accept_pair ..).mpr ?_⟩
  · intro i
    simp only [countAt,weightAt,Nat.add_zero,bit]
    split <;> split <;> omega
  · constructor
    · simp only [fits, sf, sf', mark, P]
      exact ⟨Nat.le_refl _, by omega, trivial, trivial, fun _ => trivial⟩
    · simp only [fits, st, st', mark, P]
      exact ⟨by omega, Nat.le_refl _, trivial, trivial, fun _ => trivial⟩

/-- An arrow whose support lies strictly to the right of a vacant slot
can be canceled from two labels lying to the left of that slot. -/
theorem cancel_far_tag (f g t : Arrow) (cut : Nat)
    (hf : f.hi ≤ cut) (hg : g.hi ≤ cut) (ht : cut < t.lo)
    (h : label f + label t = label g + label t) : label f = label g := by
  have related : Related [.arrow f, .arrow t] [.arrow g, .arrow t] := ofWord_eq_iff.mp h
  obtain ⟨P, valid⟩ := separated_test f t (by omega)
  have gap : countAt cut [.arrow f, .arrow t] = 0 := by
    simp [countAt, weightAt, bit, show ¬ cut < f.hi by omega, show ¬ t.lo ≤ cut by omega]
  have same := unchanged_left cut P related valid gap
  have ht' : ¬ t.hi ≤ cut := by have := t.strict; omega
  simpa only [leftValue, leftAtom, ite_eq_left hf, ite_eq_left hg, ite_eq_right ht', add_zero] using same

end StrictPresentation.Detection

/-! ## Lemma 4.2. The alternating common refinement -/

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
      · simp only [owner, ite_eq_left h]
        have := c.strict (owner c i+1)
        omega
      · simp only [owner, ite_eq_right h]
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
  rw [middleArrow, ite_eq_left (show (2*k)%2 = 0 by omega)]
  exact congrArg (fun j => StrictPresentation.Arrow.ofEmb (alpha e j) (mn e j)) (show 2*k/2 = k by omega)

private theorem middle_odd {G H : Graph} (e : GraphIso G H) (k : Nat) :
    middleArrow e (2*k+1) = .ofEmb (beta e k) (nm e k) := by
  rw [middleArrow, ite_eq_right (show ¬(2*k+1)%2=0 by omega)]
  exact congrArg (fun j => StrictPresentation.Arrow.ofEmb (beta e j) (nm e j)) (show (2*k+1)/2 = k by omega)

private def pairsLeft : Cuts := ⟨fun k => 2*k, rfl, fun _ => by omega⟩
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

/-! ## The Boolean factor of a finite interval -/

namespace FaithfulBorel.StrictPrincipal

open OnePoint Collapse Regroup StrictForward

structure Bounds (O : Collapse.Order) : Prop where
  anti : ∀ a b, O.le a b → O.le b a → a = b
  lower : ∀ a, O.le O.bot a
  upper : ∀ a, O.le a O.top

def fromOrder {A B : Collapse.Order} (ha : Bounds A) (hb : Bounds B)
    (f : A.carrier → B.carrier) (g : B.carrier → A.carrier)
    (h₁ : ∀ a, g (f a) = a) (h₂ : ∀ b, f (g b) = b)
    (h : ∀ a b, A.le a b ↔ B.le (f a) (f b)) : Iso A B where
  toFun := f
  invFun := g
  left := h₁
  right := h₂
  le_iff := h
  bot := hb.anti _ _ (h₂ B.bot ▸ (h _ _).mp (ha.lower (g B.bot))) (hb.lower _)
  top := hb.anti _ _ (hb.upper _) (h₂ B.top ▸ (h _ _).mp (ha.upper (g B.top)))

noncomputable def zero (A : BACode) := Classical.choose A.boolean.bounds_complements

theorem zero_le (A : BACode) (a : Nat) : A.le (zero A) a :=
  (Classical.choose_spec (Classical.choose_spec A.boolean.bounds_complements)).1 a

noncomputable def principal (A : BACode) (p : Nat) : Collapse.Order where
  carrier := {x : Nat // A.le x p}
  le a b := A.le a.val b.val
  bot := ⟨zero A,zero_le A p⟩
  top := ⟨p,A.boolean.refl p⟩

theorem principal_bounds (A : BACode) (p : Nat) : Bounds (principal A p) :=
  ⟨fun _ _ h k => Subtype.ext (A.boolean.antisymm _ _ h k), fun _ => zero_le A _, fun x => x.property⟩

theorem prod_bounds {A B : Collapse.Order} (ha : Bounds A) (hb : Bounds B) :
    Bounds (product A B) :=
  ⟨fun _ _ h k => Prod.ext (ha.anti _ _ h.1 k.1) (hb.anti _ _ h.2 k.2),
    fun _ => ⟨ha.lower _, hb.lower _⟩, fun _ => ⟨ha.upper _, hb.upper _⟩⟩

noncomputable def principalIso {A B : BACode} {p q : Nat} (e : PrincipalIso A B p q) :
    Iso (principal A p) (principal B q) :=
  fromOrder (principal_bounds A p) (principal_bounds B q) e.f e.g e.left_inv e.right_inv e.order_iff

noncomputable def meet (A : BACode) (a b : Nat) := Classical.choose (A.boolean.meets a b)
noncomputable def join (A : BACode) (a b : Nat) := Classical.choose (A.boolean.joins a b)

theorem mi (A : BACode) (a b : Nat) : IsMeet A.le a b (meet A a b) :=
  Classical.choose_spec (A.boolean.meets a b)
theorem jo (A : BACode) (a b : Nat) : IsJoin A.le a b (join A a b) :=
  Classical.choose_spec (A.boolean.joins a b)

theorem meet_le (A : BACode) (a b : Nat) :
    A.le (meet A a b) a ∧ A.le (meet A a b) b := (mi A a b _).mp (A.boolean.refl _)
theorem le_join (A : BACode) (a b : Nat) :
    A.le a (join A a b) ∧ A.le b (join A a b) := (jo A a b _).mp (A.boolean.refl _)

theorem meet_eq (A : BACode) {a b m} (h : IsMeet A.le a b m) : meet A a b = m :=
  A.boolean.antisymm _ _ ((h _).mpr (meet_le A a b)) ((mi A a b _).mpr ((h _).mp (A.boolean.refl _)))
theorem join_eq (A : BACode) {a b j} (h : IsJoin A.le a b j) : join A a b = j :=
  A.boolean.antisymm _ _ ((jo A a b _).mpr ((h _).mp (A.boolean.refl _))) ((h _).mpr (le_join A a b))

theorem meet_comm (A : BACode) (a b) : meet A a b = meet A b a :=
  meet_eq A (fun t => (mi A b a t).trans and_comm)
theorem meet_of_le (A : BACode) {a b} (hab : A.le a b) : meet A a b = a :=
  A.boolean.antisymm _ _ (meet_le A a b).1 ((mi A _ _ _).mpr ⟨A.boolean.refl a, hab⟩)
theorem meet_mono (A : BACode) {a a' b b'} (h : A.le a a') (h' : A.le b b') :
    A.le (meet A a b) (meet A a' b') := (mi A _ _ _).mpr
  ⟨A.boolean.trans _ _ _ (meet_le A _ _).1 h, A.boolean.trans _ _ _ (meet_le A _ _).2 h'⟩
theorem join_mono (A : BACode) {a a' b b'} (h : A.le a a') (h' : A.le b b') :
    A.le (join A a b) (join A a' b') := (jo A _ _ _).mpr
  ⟨A.boolean.trans _ _ _ h (le_join A _ _).1, A.boolean.trans _ _ _ h' (le_join A _ _).2⟩
theorem join_of_le (A : BACode) {a b} (hab : A.le a b) : join A a b = b :=
  A.boolean.antisymm _ _ ((jo A a b _).mpr ⟨hab,A.boolean.refl b⟩) (le_join A a b).2
theorem join_of_ge (A : BACode) {a b} (hba : A.le b a) : join A a b = a :=
  A.boolean.antisymm _ _ ((jo A a b _).mpr ⟨A.boolean.refl a,hba⟩) (le_join A a b).1
theorem dist (A : BACode) (a b c) :
    meet A a (join A b c) = join A (meet A a b) (meet A a c) :=
  (join_eq A (A.boolean.distrib _ _ _ _ _ _ _ (jo A b c) (mi A _ _) (mi A _ _) (mi A _ _))).symm

/-- Split the interval below p into its factors below q and below the
relative complement of q. This uses boundedness, complement and distributivity. -/
theorem split_principal_with_complement (A : BACode) {p q : Nat} (hqp : A.le q p) :
    ∃ r, IsJoin A.le q r p ∧ (∀ t, A.le t q → A.le t r → A.le t (zero A)) ∧
      Nonempty (Iso (principal A p) (product (principal A q) (principal A r))) := by
  obtain ⟨z,u,hz,hu,hcomp⟩ := A.boolean.bounds_complements
  obtain ⟨c, hmc, hjc⟩ := hcomp q
  have mc := meet_eq A hmc
  have jc := join_eq A hjc
  let r := meet A p c
  have recover (x) : join A (meet A x q) (meet A x c) = x := by
    rw [← dist, jc, meet_of_le A (hu x)]
  have leftPart {y t} (hy : A.le y q) (ht : A.le t c) : meet A (join A y t) q = y := by
    have hzero : meet A q t = z := A.boolean.antisymm _ _
      (mc ▸ meet_mono A (A.boolean.refl q) ht) (hz _)
    rw [meet_comm, dist, hzero, meet_comm A q y, meet_of_le A hy, join_of_ge A (hz y)]
  have rightPart {y t} (hy : A.le y q) (ht : A.le t c) : meet A (join A y t) c = t := by
    have hzero : meet A c y = z := A.boolean.antisymm _ _
      (by rw [meet_comm]; exact mc ▸ meet_mono A hy (A.boolean.refl c)) (hz _)
    rw [meet_comm, dist, hzero, meet_comm A c t, meet_of_le A ht, join_of_le A (hz t)]
  let f (x : (principal A p).carrier) : (product (principal A q) (principal A r)).carrier :=
    (⟨meet A x.val q,(meet_le A _ _).2⟩,
      ⟨meet A x.val c,meet_mono A x.property (A.boolean.refl c)⟩)
  let g (y : (product (principal A q) (principal A r)).carrier) : (principal A p).carrier :=
    ⟨join A y.1.val y.2.val, (jo A _ _ p).mpr
      ⟨A.boolean.trans _ _ _ y.1.property hqp, A.boolean.trans _ _ _ y.2.property (meet_le A p c).1⟩⟩
  have eqJoin : join A q r = p := by
    have h := recover p
    rw [meet_comm A p q, meet_of_le A hqp] at h
    exact h
  refine ⟨r, eqJoin ▸ jo A q r, ?_, ⟨fromOrder (principal_bounds A p) (prod_bounds (principal_bounds A q) (principal_bounds A r))
    f g (fun x => Subtype.ext (recover x.val)) ?_ ?_⟩⟩
  · exact fun t htq htr => A.boolean.trans _ _ _
      ((hmc t).mpr ⟨htq, A.boolean.trans _ _ _ htr (meet_le A p c).2⟩) (hz (zero A))
  · intro y
    have ht := A.boolean.trans _ _ _ y.2.property (meet_le A p c).2
    exact Prod.ext (Subtype.ext (leftPart y.1.property ht)) (Subtype.ext (rightPart y.1.property ht))
  · intro x y
    refine ⟨fun h => ⟨meet_mono A h (A.boolean.refl q), meet_mono A h (A.boolean.refl c)⟩, ?_⟩
    intro h
    change A.le x.val y.val
    exact recover y.val ▸ recover x.val ▸ join_mono A h.1 h.2

theorem split_principal (A : BACode) {p q : Nat} (hqp : A.le q p) :
    ∃ r, Nonempty (Iso (principal A p) (product (principal A q) (principal A r))) := by
  obtain ⟨r,_,_,h⟩ := split_principal_with_complement A hqp
  exact ⟨r,h⟩

theorem window_bounds (F : Factors) (L : FactorLaws F) (G : Graph) (a k : Nat) :
    Bounds (window (family F G) a k) where
  anti x y h t := funext (fun i => Subtype.ext ((L _ _).antisymm (x i).property (y i).property (h i) (t i)))
  lower x i := (L _ _).lower (x i).property
  upper x i := (L _ _).upper (x i).property

/-- Read the coordinates inside the interval. The inverse fills every
other coordinate with zero and takes the name of that eventually-zero section. -/
noncomputable def intervalWindow (F : Factors) (L : FactorLaws F) (G : Graph) (a k : Nat) :
    Iso (principal (graphSum F L G) (intervalTop F G a (a+k+1))) (window (family F G) a k) := by
  let A := graphSum F L G
  let b := a+k+1
  let p := intervalTop F G a b
  let W := window (family F G) a k
  let v (x i : Nat) := (present F G x i).val
  have hv (x i : Nat) : F.carrier i (graphPrefix G i) (v x i) := (present F G x i).property
  have hp (i) : v p i = intervalBit a b i := intervalTop_at F G a b i
  have outside (x : (principal A p).carrier) (i) (h : ¬ (a ≤ i ∧ i < b)) : v x.val i = 0 := by
    have h₀ : F.le i (graphPrefix G i) (v x.val i) (v p i) := x.property i
    rw [hp, intervalBit, ite_eq_right h] at h₀
    exact (L _ _).antisymm (hv _ _) (F.zero_mem _ _) h₀ ((L _ _).lower (hv _ _))
  let pos (i : Nat) (h : a ≤ i ∧ i < b) : Fin (k+1) := ⟨i-a, by dsimp [b] at h; omega⟩
  have repos (i) (h : a ≤ i ∧ i < b) : a+(pos i h).val = i := Nat.add_sub_of_le h.1
  let extn (t : W.carrier) (i : Nat) : Nat := if h : a ≤ i ∧ i < b then (t (pos i h)).val else 0
  have here (j : Fin (k+1)) : a ≤ a+j.val ∧ a+j.val < b := by dsimp [b]; omega
  have extAt (t : W.carrier) (j : Fin (k+1)) : extn t (a+j.val) = (t j).val := by
    unfold extn
    rw [dite_eq_left (here j)]
    have hi : pos (a+j.val) (here j) = j := Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hi]
  have good (t : W.carrier) : Section (extn t) :=
    ⟨0,Or.inl rfl,b,fun i hi => by simp [extn,Nat.not_lt.mpr hi]⟩
  have mem (t : W.carrier) (i) : F.carrier i (graphPrefix G i) (extn t i) := by
    by_cases h : a ≤ i ∧ i < b
    · simp only [extn,dite_eq_left h]
      exact Eq.mp (congrArg (fun j => F.carrier j (graphPrefix G j) (t (pos i h)).val)
        (repos i h)) (t (pos i h)).property
    · simpa only [extn,dite_eq_right h] using F.zero_mem i (graphPrefix G i)
  have named (t : W.carrier) : ∃ x, ∀ i, v x i = extn t i := by
    obtain ⟨x,hx,_⟩ := section_has_unique_name canonicalCatalog F graphPrefix G _ (good t) (mem t)
    exact ⟨x, fun i => congrFun hx i⟩
  let nm (t : W.carrier) := Classical.choose (named t)
  have hn (t : W.carrier) (i : Nat) : v (nm t) i = extn t i := Classical.choose_spec (named t) i
  let f (x : (principal A p).carrier) : W.carrier := fun j => present F G x.val (a+j.val)
  let g (t : W.carrier) : (principal A p).carrier := ⟨nm t, by
    intro i
    change F.le i (graphPrefix G i) (v (nm t) i) (v p i)
    rw [hn, hp]
    by_cases h : a ≤ i ∧ i < b
    · simpa only [intervalBit, ite_eq_left h] using (L _ _).upper (mem t i)
    · simpa only [intervalBit, ite_eq_right h, extn, dite_eq_right h] using (L _ _).refl (F.zero_mem i (graphPrefix G i))⟩
  apply fromOrder (principal_bounds A p) (window_bounds F L G a k) f g
  · intro x
    apply Subtype.ext
    apply present_inj F G
    funext i
    apply Subtype.ext
    change v (nm (f x)) i = v x.val i
    rw [hn]
    by_cases h : a ≤ i ∧ i < b
    · simp only [extn,dite_eq_left h]
      change v x.val (a+(pos i h).val) = _
      rw [repos i h]
    · simp only [extn,dite_eq_right h,outside x i h]
  · intro t
    funext j
    exact Subtype.ext ((hn t (a+j.val)).trans (extAt t j))
  · intro x y
    refine ⟨fun h j => h (a+j.val), fun h i => ?_⟩
    by_cases hi : a ≤ i ∧ i < b
    · have h' := h (pos i hi)
      change F.le (a+(pos i hi).val) (graphPrefix G _) (v x.val (a+(pos i hi).val))
        (v y.val (a+(pos i hi).val)) at h'
      rw [repos i hi] at h'
      exact h'
    · change F.le i (graphPrefix G i) (v x.val i) (v y.val i)
      rw [outside x i hi, outside y i hi]
      exact (L _ _).refl (F.zero_mem _ _)

/-- The Boolean factor below a nonempty consecutive interval realizes the
single composite embedding label. -/
noncomputable def intervalIso {M : Type} [Add M] {T : Labels M} {F : Factors}
    (D : FactorData T F) (L : FactorLaws F) (G : Graph) (a b : Nat) (h : a < b) :
    Iso (principal (graphSum F L G) (intervalTop F G a b)) (D.algebra (span T G a b h)) := by
  have castTo (k j : Nat) (hj : a+k+1=j) (ha : a<j) :
      Iso (principal (graphSum F L G) (intervalTop F G a j)) (D.algebra (span T G a j ha)) := by
    subst j
    apply Iso.trans (intervalWindow F L G a k)
    rw [← block_span]
    exact realizeWindow D.algebra D.plus (family F G) (fun i => T.tag (stepArrow G i)) (D.stage G) a k
  exact castTo (b-a-1) b (by omega) h

def ident (A : Collapse.Order) : Iso A A :=
  ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl,rfl,rfl⟩

/-- The divisor clause of rigid Ketonen realization, specialized to
nonzero strict-arrow labels and actual countable Boolean principal factors. -/
def FactorRigidity {M : Type} [Add M] {T : Labels M} {F : Factors} (D : FactorData T F) : Prop :=
  ∀ (f g : StrictPresentation.Arrow) (A : BACode) (r : Nat),
    Iso (D.algebra (T.tag f)) (product (D.algebra (T.tag g)) (principal A r)) →
    ∃ z : M, T.tag f = T.tag g + z

/-- A stage contained as a principal factor below a finite interval has
a label which divides the composite label of that interval. -/
theorem factor_divides_interval {M : Type} [Add M] {T : Labels M} {F : Factors}
    (D : FactorData T F) (L : FactorLaws F) (rigid : FactorRigidity D) (G H : Graph)
    {a b c d q : Nat} (hab : a < b) (hcd : c < d)
    (hq : (graphSum F L G).le q (intervalTop F G a b))
    (e : PrincipalIso (graphSum F L G) (graphSum F L H) q (intervalTop F H c d)) :
    ∃ z : M, span T G a b hab = span T H c d hcd + z := by
  obtain ⟨r,⟨split⟩⟩ := split_principal _ hq
  let source := intervalIso D L G a b hab
  let target := (principalIso e).trans (intervalIso D L H c d hcd)
  exact rigid (.ofEmb (inclusion G (Nat.le_of_lt hab)) hab)
    (.ofEmb (inclusion H (Nat.le_of_lt hcd)) hcd) (graphSum F L G) r
    ((source.symm.trans split).trans (target.prod (ident _)))

/-- A concrete finite interval cannot contain the target's point at
infinity after an isomorphism. A sufficiently distant stage dividing its
label would violate interval containment in the strict monoid. -/
theorem image_interval_bounded {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) (rigid : FactorRigidity D) {G H : Graph}
    (e : BAIso (graphSum F L G) (graphSum F L H)) {a b : Nat} (hab : a < b) :
    ∃ n, (graphSum F L H).le (e.f (intervalTop F G a b)) (intervalTop F H 0 n) := by
  apply image_below_finite_prefix F L H e (intervalTop F G a b)
  refine ⟨b, ?_⟩
  rintro j hj q hq ⟨i⟩
  obtain ⟨z,hz⟩ := factor_divides_interval D L rigid G H hab (Nat.lt_succ_self j) hq i
  have h := StrictPresentation.Detection.divisor_bounds
    (f := .ofEmb (inclusion G (Nat.le_of_lt hab)) hab)
    (g := .ofEmb (inclusion H (Nat.le_succ j)) (Nat.lt_succ_self j)) z hz
  have bad : j+1 ≤ b := h.2
  omega

end FaithfulBorel.StrictPrincipal

namespace FaithfulBorel.RelativePieces
open StrictPrincipal Collapse

/-- The piece r of p lying outside q, expressed using order alone. -/
def Piece (A : BACode) (q r p : Nat) :=
  IsJoin A.le q r p ∧ ∀ i, A.le i q → A.le i r → A.le i (zero A)

theorem Piece.lowers {A : BACode} {q r p} (h : Piece A q r p) :
    A.le q p ∧ A.le r p := (h.1 p).mp (A.boolean.refl p)

theorem Piece.disjoint {A : BACode} {q r p} (h : Piece A q r p) :
    meet A q r = zero A :=
  A.boolean.antisymm _ _ (h.2 _ (meet_le ..).1 (meet_le ..).2) (zero_le ..)

theorem Piece.comm {A : BACode} {q r p} (h : Piece A q r p) : Piece A r q p :=
  ⟨fun t => (h.1 t).trans and_comm, fun t hr hq => h.2 t hq hr⟩

theorem le_from_join {A : BACode} {q r s p} (h : IsJoin A.le q r p)
    (hs : A.le s p) (dis : meet A s q = zero A) : A.le s r := by
  have e : s = join A (meet A s q) (meet A s r) := by
    calc
      s = meet A s p := (meet_of_le A hs).symm
      _ = meet A s (join A q r) := congrArg _ (join_eq A h).symm
      _ = _ := dist A _ _ _
  exact e ▸ ((jo A _ _ _).mpr ⟨dis ▸ zero_le A r, (meet_le A s r).2⟩)

theorem Piece.unique {A : BACode} {q r s p}
    (h : Piece A q r p) (k : Piece A q s p) : r = s :=
  A.boolean.antisymm _ _ (le_from_join k.1 h.lowers.2 h.comm.disjoint)
    (le_from_join h.1 k.lowers.2 k.comm.disjoint)

noncomputable def difference (A : BACode) {q p} (h : A.le q p) : Nat :=
  Classical.choose (split_principal_with_complement A h)

theorem difference_spec (A : BACode) {q p} (h : A.le q p) :
    Piece A q (difference A h) p :=
  ⟨(Classical.choose_spec (split_principal_with_complement A h)).1,
    (Classical.choose_spec (split_principal_with_complement A h)).2.1⟩

noncomputable def Piece.iso {A : BACode} {q r p} (h : Piece A q r p) :
    Iso (principal A p) (product (principal A q) (principal A r)) := by
  apply Classical.choice
  obtain ⟨s,hj,hd,⟨e⟩⟩ := split_principal_with_complement A h.lowers.1
  have eq := h.unique (show Piece A q s p from ⟨hj,hd⟩)
  exact ⟨eq ▸ e⟩

theorem join_zero_zero (A : BACode) : join A (zero A) (zero A) = zero A :=
  join_of_le A (A.boolean.refl _)

/-- Consecutive differences d and e are disjoint. Their join is the
    difference over the whole two-step interval. -/
theorem Piece.combine {A : BACode} {x d y e z}
    (h : Piece A x d y) (k : Piece A y e z) :
    Piece A x (join A d e) z ∧ Piece A d e (join A d e) := by
  have de : Piece A d e (join A d e) :=
    ⟨jo A d e, fun i hd he => k.2 i (A.boolean.trans _ _ _ hd h.lowers.2) he⟩
  refine ⟨⟨?_,?_⟩,de⟩
  · intro t
    exact (k.1 t).trans (((and_congr (h.1 t) Iff.rfl).trans and_assoc).trans
      (and_congr Iff.rfl (jo A d e t).symm))
  · intro t hx ht
    have xe : meet A x e = zero A :=
      A.boolean.antisymm _ _ (k.2 _ (A.boolean.trans _ _ _ (meet_le A x e).1 h.lowers.1)
        (meet_le A x e).2) (zero_le ..)
    have ee : meet A x (join A d e) = zero A := by rw [dist, h.disjoint, xe, join_zero_zero]
    exact ee ▸ (mi A _ _ t).mpr ⟨hx,ht⟩

theorem apply_zero {A B : BACode} (e : BAIso A B) : e.f (zero A) = zero B := by
  apply B.boolean.antisymm _ _ _ (zero_le B _)
  simpa only [e.right_inv] using (e.order_iff _ _).mp (zero_le A (e.g (zero B)))

theorem Piece.map {A B : BACode} (e : BAIso A B) {q r p} (h : Piece A q r p) :
    Piece B (e.f q) (e.f r) (e.f p) := by
  constructor
  · intro t
    have k := ((e.order_iff p (e.g t)).symm.trans (h.1 _)).trans
      (and_congr (e.order_iff _ _) (e.order_iff _ _))
    simpa only [e.right_inv] using k
  · intro t hq hr
    have q' := (e.order_iff (e.g t) q).mpr (by simpa only [e.right_inv] using hq)
    have r' := (e.order_iff (e.g t) r).mpr (by simpa only [e.right_inv] using hr)
    simpa only [e.right_inv, apply_zero] using (e.order_iff _ _).mp (h.2 _ q' r')

end FaithfulBorel.RelativePieces

/-! ## Recovering the two-step composite from stable complements -/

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
    simpa only [extendMap, dite_eq_left hx] using ((f k).map ⟨x,hx⟩).isLt
  · intro k y hy
    simpa only [extendMap, dite_eq_left hy] using ((g k).map ⟨y,hy⟩).isLt
  · intro k x y hx hy
    simpa only [induced_at, extendMap, dite_eq_left hx, dite_eq_left hy] using
      (f k).induced ⟨x,hx⟩ ⟨y,hy⟩
  · intro k x hx
    simp only [extendMap, dite_eq_left hx, dite_eq_left ((f k).map ⟨x,hx⟩).isLt]
    exact congrArg (fun e => (e.map ⟨x,hx⟩).val) (leftInv k)
  · intro k y hy
    simp only [extendMap, dite_eq_left hy, dite_eq_left ((g k).map ⟨y,hy⟩).isLt]
    exact congrArg (fun e => (e.map ⟨y,hy⟩).val) (rightInv k)

end FaithfulBorel.StrictCoherence

/-! ## Lemma 4.3. Reflection of graph isomorphism -/

namespace FaithfulBorel.StrictLadder

open Collapse OnePoint Regroup StrictForward StrictPrincipal RelativePieces StrictCoherence

/-- Monotonicity of characteristic elements under interval inclusion. -/
theorem interval_mono (F : Factors) (L : FactorLaws F) (G : Graph) {a b c d : Nat}
    (h₁ : c ≤ a) (h₂ : b ≤ d) :
    (graphSum F L G).le (intervalTop F G a b) (intervalTop F G c d) := by
  intro i
  change F.le i (graphPrefix G i)
    (canonicalCatalog.val (index canonicalCatalog F graphPrefix G (intervalTop F G a b)) i)
    (canonicalCatalog.val (index canonicalCatalog F graphPrefix G (intervalTop F G c d)) i)
  rw [intervalTop_at, intervalTop_at]
  by_cases hs : a ≤ i ∧ i < b
  · have ht : c ≤ i ∧ i < d := by omega
    simpa only [intervalBit, ite_eq_left hs, ite_eq_left ht] using (L _ _).refl (F.one_mem i (graphPrefix G i))
  · by_cases ht : c ≤ i ∧ i < d
    · simpa only [intervalBit, ite_eq_right hs, ite_eq_left ht] using (L _ _).lower (F.one_mem i (graphPrefix G i))
    · simpa only [intervalBit, ite_eq_right hs, ite_eq_right ht] using (L _ _).lower (F.zero_mem i (graphPrefix G i))

theorem prefix_mono (F : Factors) (L : FactorLaws F) (G : Graph) {a b : Nat} (hab : a ≤ b) :
    (graphSum F L G).le (intervalTop F G 0 a) (intervalTop F G 0 b) :=
  interval_mono F L G (Nat.le_refl _) hab

/-- Cutting a prefix at a gives its prefix and its complementary consecutive block. -/
theorem prefix_piece (F : Factors) (L : FactorLaws F) (G : Graph) {a b : Nat} (hab : a ≤ b) :
    Piece (graphSum F L G) (intervalTop F G 0 a) (intervalTop F G a b) (intervalTop F G 0 b) := by
  let v (s i : Nat) := (present F G s i).val
  let A := graphSum F L G
  have mem (s i : Nat) : F.carrier i (graphPrefix G i) (v s i) := (present F G s i).property
  have bit (u w i : Nat) : v (intervalTop F G u w) i = intervalBit u w i := intervalTop_at F G u w i
  refine ⟨?_, ?_⟩
  · intro t
    refine ⟨fun h => ⟨A.boolean.trans _ _ _ (prefix_mono F L G hab) h,
      A.boolean.trans _ _ _ (interval_mono F L G (Nat.zero_le a) (Nat.le_refl b)) h⟩, ?_⟩
    rintro ⟨hleft,hright⟩ i
    change F.le i (graphPrefix G i) (v (intervalTop F G 0 b) i) (v t i)
    rw [bit]
    by_cases h : i < a
    · have h' : i < b := Nat.lt_of_lt_of_le h hab
      have z : F.le i (graphPrefix G i) (v (intervalTop F G 0 a) i) (v t i) := hleft i
      simpa [bit,intervalBit,h,h'] using z
    · by_cases h' : i < b
      · have hi : a ≤ i := Nat.le_of_not_lt h
        have z : F.le i (graphPrefix G i) (v (intervalTop F G a b) i) (v t i) := hright i
        simpa [bit,intervalBit,hi,h'] using z
      · simpa [intervalBit,h'] using (L _ _).lower (mem t i)
  · intro t hleft hright i
    change F.le i (graphPrefix G i) (v t i) (v (zero A) i)
    have h₀ : F.le i (graphPrefix G i) (v t i) 0 := by
      by_cases h : i < a
      · have z : F.le i (graphPrefix G i) (v t i) (v (intervalTop F G a b) i) := hright i
        simpa [bit,intervalBit,Nat.not_le.mpr h] using z
      · have z : F.le i (graphPrefix G i) (v t i) (v (intervalTop F G 0 a) i) := hleft i
        simpa [bit,intervalBit,h] using z
    exact (L _ _).trans (mem t i) (F.zero_mem _ _) (mem _ i) h₀ ((L _ _).lower (mem _ i))

/-- A ladder of prefix units in one ambient Boolean algebra. Its left
vertices are images of source prefixes and its right vertices are target prefixes. -/
structure Ladder {F : Factors} {L : FactorLaws F} {G H : Graph}
    (e : BAIso (graphSum F L G) (graphSum F L H)) where
  m : Nat → Nat
  n : Nat → Nat
  pos : ∀ k, 0 < m k
  mn : ∀ k, m k < n k
  nm : ∀ k, n k < m (k+1)
  forward : ∀ k, (graphSum F L H).le (e.f (intervalTop F G 0 (m k))) (intervalTop F H 0 (n k))
  backward : ∀ k, (graphSum F L H).le (intervalTop F H 0 (n k)) (e.f (intervalTop F G 0 (m (k+1))))

private theorem larger_prefix {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) (rigid : FactorRigidity D) {G H : Graph}
    (e : BAIso (graphSum F L G) (graphSum F L H)) (m : Nat) :
    ∃ n, m < n ∧ (graphSum F L H).le (e.f (intervalTop F G 0 m)) (intervalTop F H 0 n) := by
  obtain ⟨n,hn⟩ := image_interval_bounded D L rigid e (Nat.zero_lt_succ m)
  refine ⟨max (m+1) n, Nat.le_max_left _ _, ?_⟩
  have h := (e.order_iff _ _).mp (prefix_mono F L G (Nat.le_succ m))
  exact (graphSum F L H).boolean.trans _ _ _ h ((graphSum F L H).boolean.trans _ _ _ hn
    (prefix_mono F L H (Nat.le_max_right _ _)))

noncomputable def buildLadder {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) (rigid : FactorRigidity D) {G H : Graph}
    (e : BAIso (graphSum F L G) (graphSum F L H)) : Ladder e := by
  let f := fun m => Classical.choose (larger_prefix D L rigid e m)
  let g := fun n => Classical.choose (larger_prefix D L rigid e.symm n)
  have hf (m) := Classical.choose_spec (larger_prefix D L rigid e m)
  have hg (n) := Classical.choose_spec (larger_prefix D L rigid e.symm n)
  let m : Nat → Nat := Nat.rec 1 (fun _ old => g (f old))
  let n := fun k => f (m k)
  have pos (k : Nat) : 0 < m k := by
    cases k with
    | zero => exact Nat.zero_lt_succ 0
    | succ k => exact Nat.zero_lt_of_lt (hg (n k)).1
  refine ⟨m,n,pos,fun k => (hf (m k)).1,fun k => (hg (n k)).1,fun k => (hf (m k)).2,?_⟩
  intro k
  have h := (e.order_iff _ _).mp (hg (n k)).2
  simp only [BAIso.symm, e.right_inv] at h
  exact h

/-- The two rigidity clauses on the same Boolean family used for the
one-point sum. The remainder clause only concerns nonzero monoid elements. -/
structure Realization {F : Factors} (D : FactorData presentedLabels F) : Prop where
  reflect : ∀ {a b}, Iso (D.algebra a) (D.algebra b) → a = b
  remainder : ∀ {a b : StrictPresentation.Presented}, a ≠ 0 → b ≠ 0 → ∀ E : Collapse.Order,
    Iso (D.algebra b) (product (D.algebra a) E) →
    ∃ t, a + t = b ∧ ∀ s, s ≠ 0 → Nonempty (Iso (product E (D.algebra s)) (D.algebra (t+s)))

def Realization.R {F : Factors} {D : FactorData presentedLabels F} (real : Realization D) :
    RigidFamily := ⟨D.algebra,D.plus,real.reflect,real.remainder⟩

theorem Realization.divisor {F : Factors} {D : FactorData presentedLabels F} (real : Realization D) :
    FactorRigidity D := by
  intro f g A r e
  obtain ⟨z,hz,_⟩ := real.remainder (StrictPresentation.label_ne_zero g)
    (StrictPresentation.label_ne_zero f) (principal A r) e
  exact ⟨z,hz.symm⟩

/-- Identify the algebra of a concrete interval after transporting it
through an ambient isomorphism. -/
noncomputable def mappedInterval {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) {G H : Graph} (e : BAIso (graphSum F L G) (graphSum F L H))
    (a b : Nat) (hab : a < b) :
    Iso (principal (graphSum F L H) (e.f (intervalTop F G a b))) (D.algebra (blockIndex G hab)) :=
  (principalIso (restrictPrincipal e (intervalTop F G a b))).symm.trans (intervalIso D L G a b hab)

private noncomputable def castTop {A : BACode} {p q : Nat} (h : p = q) : Iso (principal A p) (principal A q) :=
  h ▸ ident _

/-- Two consecutive relative differences multiply to the principal
factor of their union. Its top can also be specified by a second
decomposition of the same interval. -/
noncomputable def pairFactors {A : BACode} {x d y t z w : Nat} (first : Piece A x d y)
    (second : Piece A y t z) (outer : Piece A x w z) :
    Iso (product (principal A d) (principal A t)) (principal A w) :=
  let both := first.combine second
  both.2.iso.symm.trans (castTop (both.1.unique outer))

/-- Work in the target algebra throughout. Its alternating differences
give all four local product decompositions of the reflection argument. -/
noncomputable def alternatingFactors {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) (real : Realization D) {G H : Graph}
    (e : BAIso (graphSum F L G) (graphSum F L H)) : AlternatingFactors real.R G H := by
  let T := buildLadder D L real.divisor e
  let A := graphSum F L H
  let x := fun k => e.f (intervalTop F G 0 (T.m k))
  let y := fun k => intervalTop F H 0 (T.n k)
  let d := fun k => difference A (T.forward k)
  let s := fun k => difference A (T.backward k)
  have first (k) : Piece A (x k) (d k) (y k) := difference_spec A (T.forward k)
  have second (k) : Piece A (y k) (s k) (x (k+1)) := difference_spec A (T.backward k)
  have xpos (k) : Iso (principal A (x k)) (D.algebra (blockIndex G (T.pos k))) :=
    mappedInterval D L e _ _ (T.pos k)
  have ypos (k) : Iso (principal A (y k)) (D.algebra (blockIndex H (Nat.lt_trans (T.pos k) (T.mn k)))) :=
    intervalIso D L H _ _ (Nat.lt_trans (T.pos k) (T.mn k))
  refine {
    m := T.m, n := T.n, positive := T.pos, mn := T.mn, nm := T.nm,
    D := fun k => principal A (d k), E := fun k => principal A (s k),
    splitForward := fun k => ⟨((ypos k).symm.trans (first k).iso).trans ((xpos k).prod (ident _))⟩,
    splitBackward := fun k => ⟨((xpos (k+1)).symm.trans (second k).iso).trans ((ypos k).prod (ident _))⟩,
    pairG := ?_, pairH := ?_ }
  · intro k
    have hk := Nat.lt_trans (T.mn k) (T.nm k)
    have outer := Piece.map e (prefix_piece F L G (Nat.le_of_lt hk))
    exact ⟨(pairFactors (first k) (second k) outer).trans (mappedInterval D L e _ _ hk)⟩
  · intro k
    have hk := Nat.lt_trans (T.nm k) (T.mn (k+1))
    have outer := prefix_piece F L H (Nat.le_of_lt hk)
    exact ⟨(pairFactors (second k) (first (k+1)) outer).trans (intervalIso D L H _ _ hk)⟩

/-- Lemma 4.3 for the strict presentation. The hypotheses supply the
local Ketonen factor family. The graph isomorphism and its compatible
finite approximations are constructed from the given Boolean isomorphism. -/
noncomputable def strict_reflect {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) (real : Realization D) {G H : Graph}
    (e : BAIso (graphSum F L G) (graphSum F L H)) : GraphIso G H :=
  iso_of_alternating_factors real.R G H (alternatingFactors D L real e)

end FaithfulBorel.StrictLadder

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


end FaithfulBorel.RangeClass

namespace FaithfulBorel.RangeClass

/-- Nonempty, downward closed, upward directed and proper. -/
structure ProperIdeal (r : Nat → Nat → Prop) (I : Nat → Prop) : Prop where
  inhabited : ∃ a, I a
  down : ∀ a b, I b → r a b → I a
  directed : ∀ a b, I a → I b → ∃ p, I p ∧ r a p ∧ r b p
  proper : ∃ a, ¬ I a

/-- The countable test in the range criterion expresses actual maximality
among all proper ideals. The proof only needs binary joins and a top. -/
theorem maximalIdeal_iff {X : Type} (leAt : Nat → Nat → X → Prop)
    (I : Nat → X → Prop) (x : X)
    (refl : ∀ a, leAt a a x)
    (trans : ∀ a b c, leAt a b x → leAt b c x → leAt a c x)
    (sup : Nat → Nat → Nat)
    (join : ∀ a b t, leAt (sup a b) t x ↔ leAt a t x ∧ leAt b t x)
    (top : Nat) (leTop : ∀ a, leAt a top x) :
    maximalIdeal leAt I x ↔
      ProperIdeal (fun a b => leAt a b x) (fun a => I a x) ∧
      ∀ J, ProperIdeal (fun a b => leAt a b x) J →
        (∀ a, I a x → J a) → ∀ a, J a → I a x := by
  classical
  have left (a b : Nat) := ((join a b _).mp (refl (sup a b))).1
  have right (a b : Nat) := ((join a b _).mp (refl (sup a b))).2
  constructor
  · rintro ⟨inh, down, directed, proper, maxTest⟩
    refine ⟨⟨inh, down, directed, proper⟩, ?_⟩
    intro J hJ subset a ha
    apply Classical.byContradiction
    intro outside
    obtain ⟨p, hp, covers⟩ := maxTest a outside
    obtain ⟨t, ht, hat, hpt⟩ := hJ.directed a p ha (subset p hp)
    obtain ⟨u, hu⟩ := hJ.proper
    exact hu (hJ.down u t ht (covers t hat hpt u))
  · rintro ⟨hI, maximal⟩
    refine ⟨hI.inhabited, hI.down, hI.directed, hI.proper, ?_⟩
    intro a outside
    -- The ideal generated by I and a consists of elements below a ∨ p,
    -- for p in I. If it misses top it contradicts maximality.
    let J := fun b => ∃ p, I p x ∧ leAt b (sup a p) x
    have memTop : J top := by
      apply Classical.byContradiction
      intro missing
      have subset (b : Nat) (hb : I b x) : J b := ⟨b, hb, right a b⟩
      obtain ⟨p, hp⟩ := hI.inhabited
      have memA : J a := ⟨p, hp, left a p⟩
      apply outside
      apply maximal J _ subset a memA
      refine ⟨⟨a, memA⟩, ?_, ?_, ⟨top, missing⟩⟩
      · rintro b c ⟨s, hs, hcs⟩ hbc
        exact ⟨s, hs, trans _ _ _ hbc hcs⟩
      · rintro b c ⟨s, hs, hbs⟩ ⟨t, ht, hct⟩
        obtain ⟨u, hu, hsu, htu⟩ := hI.directed _ _ hs ht
        refine ⟨sup a u, ⟨u, hu, refl _⟩, ?_, ?_⟩
        · exact trans _ _ _ hbs ((join _ _ _).mpr ⟨left a u, trans _ _ _ hsu (right a u)⟩)
        · exact trans _ _ _ hct ((join _ _ _).mpr ⟨left a u, trans _ _ _ htu (right a u)⟩)
    obtain ⟨p, hp, htop⟩ := memTop
    exact ⟨p, hp, fun t hat hpt u => trans _ _ _ (leTop u)
      (trans _ _ _ htop ((join a p t).mpr ⟨hat, hpt⟩))⟩

end FaithfulBorel.RangeClass

namespace FaithfulBorel.ScottTests

/-- Infinitary order formulas with free variables in a fixed finite context.
    Negation and countable conjunction supply all Boolean connectives.
    The bound variable of an existential receives index zero. -/
inductive OrderFormula : Nat → Type where
  | eqVar {n} (i j : Fin n) : OrderFormula n
  | leVar {n} (i j : Fin n) : OrderFormula n
  | neg {n} (p : OrderFormula n) : OrderFormula n
  | conj {n} (p : Nat → OrderFormula n) : OrderFormula n
  | ex {n} (p : OrderFormula (n + 1)) : OrderFormula n

/-- Evaluate in the order of the principal ideal below q, with an
    assignment v for free variables. For sentences the context is empty. -/
def eval {n : Nat} (p : OrderFormula n) (B : BACode) (q : Nat)
    (v : Fin n → Nat) : Prop :=
  match p with
  | .eqVar i j => v i = v j
  | .leVar i j => B.le (v i) (v j)
  | .neg p => ¬ eval p B q v
  | .conj p => ∀ k, eval (p k) B q v
  | .ex p => ∃ a, B.le a q ∧ eval p B q (Fin.cases a v)

theorem eval_measurable {n : Nat} (p : OrderFormula n) :
    ∀ q (v : Fin n → Nat), baSpace.measurable (fun B => eval p B q v) := by
  induction p with
  | eqVar i j => exact fun _ v => baSpace.const (v i = v j)
  | leVar i j => exact fun _ v => measurable_order (v i) (v j)
  | neg p ih => exact fun q v => baSpace.compl (ih q v)
  | conj p ih => exact fun q v => baSpace.allNat (fun k => ih k q v)
  | ex p ih => exact fun q v => baSpace.union (fun a =>
      baSpace.inter (measurable_order a q) (ih q (Fin.cases a v)))

private theorem extendAssignment {n : Nat} {f : Nat → Nat} {a b : Nat}
    {v w : Fin n → Nat} (h : f a = b) (hv : ∀ i, f (v i) = w i) :
    ∀ i, f (Fin.cases a v i) = Fin.cases b w i :=
  Fin.cases h (fun i => hv i)

theorem eval_iso {A B : BACode} (e : BAIso A B) {n : Nat} (p : OrderFormula n) :
    ∀ q (v w : Fin n → Nat), (∀ i, e.f (v i) = w i) →
      (eval p A q v ↔ eval p B (e.f q) w) := by
  induction p with
  | eqVar i j =>
    intro q v w hv
    change (v i = v j) ↔ w i = w j
    rw [← hv i, ← hv j]
    exact ⟨congrArg _, fun h => by simpa only [e.left_inv] using congrArg e.g h⟩
  | leVar i j =>
    intro q v w hv
    change A.le (v i) (v j) ↔ B.le (w i) (w j)
    rw [← hv i, ← hv j]
    exact e.order_iff _ _
  | neg p ih => exact fun q v w hv => not_congr (ih q v w hv)
  | conj p ih => exact fun q v w hv => forall_congr' (fun k => ih k q v w hv)
  | ex p ih =>
    intro q v w hv
    constructor
    · rintro ⟨a, ha, hp⟩
      exact ⟨e.f a, (e.order_iff _ _).mp ha, (ih q _ _ (extendAssignment rfl hv)).mp hp⟩
    · rintro ⟨b, hb, hp⟩
      have hab := e.right_inv b
      refine ⟨e.g b, (e.order_iff _ _).mpr ?_, (ih q _ _ (extendAssignment hab hv)).mpr hp⟩
      simpa only [hab] using hb

/-- For an intended family of block algebras, choose a Scott sentence for
    each isomorphism type. Its characterization of that type is the
    external Scott-sentence input. -/
def block (sentence : Nat → OrderFormula 0) (g q : Nat) (B : BACode) : Prop :=
  eval (sentence g) B q Fin.elim0

theorem block_measurable (sentence : Nat → OrderFormula 0) (g q : Nat) :
    baSpace.measurable (block sentence g q) :=
  eval_measurable (sentence g) q Fin.elim0

theorem block_iso (sentence : Nat → OrderFormula 0) {A B : BACode}
    (e : BAIso A B) (g q : Nat) :
    block sentence g q A ↔ block sentence g (e.f q) B :=
  eval_iso e (sentence g) q _ _ (fun i => Fin.elim0 i)

end FaithfulBorel.ScottTests

/-! ## Lemma 4.4. Borel recognition by exact relative factors -/

namespace FaithfulBorel.ExactRange

open StrictPresentation (Arrow Emb)

/-- A nonempty labeled finite graph, as required for a positive prefix. -/
structure Stage where
  size : Nat
  graph : StrictPresentation.Graph size
  pos : 0 < size

def emptyGraph : StrictPresentation.Graph 0 where
  edge _ _ := False
  symm _ _ h := h
  loopless _ h := h

def Stage.prefixArrow (F : Stage) : Arrow :=
  .ofEmb (F := emptyGraph) (H := F.graph)
    ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ F.pos

def targetStage (u : Arrow) : Stage :=
  ⟨u.hi,u.target,Nat.lt_of_le_of_lt (Nat.zero_le _) u.strict⟩

def startsAt (F : Stage) (u : Arrow) : Prop :=
  (Sigma.mk F.size F.graph : (n : Nat) × StrictPresentation.Graph n) = ⟨u.lo,u.source⟩

abbrev Sentences := Arrow → ScottTests.OrderFormula 0

def block (S : Sentences) (u : Arrow) (x : Nat) (A : BACode) : Prop :=
  ScottTests.eval (S u) A x Fin.elim0

def ideal (S : Sentences) (a : Nat) (A : BACode) : Prop :=
  ∃ x, A.le a x ∧ ∃ F : Stage, block S F.prefixArrow x A

/-- The intrinsic equation d = z ∧ ¬x, for x below z. The second
    conjunct says that every common lower bound of x and d is bottom. -/
def difference (A : BACode) (x d z : Nat) : Prop :=
  IsJoin A.le x d z ∧ ∀ t, A.le t x → A.le t d → ∀ j, A.le t j

/-- Exact range criterion of the revised manuscript. The type test on d
    records the transition embedding itself. -/
def candidate (S : Sentences) (A : BACode) : Prop :=
  RangeClass.maximalIdeal (fun a b (B : BACode) => B.le a b) (ideal S) A ∧
    ∀ (x y : Nat) (F : Stage), block S F.prefixArrow x A → ideal S y A →
      ∃ z d, ideal S z A ∧ A.le x z ∧ A.le y z ∧ difference A x d z ∧
        ∃ u : Arrow, startsAt F u ∧ block S u d A

private def firstStage : Stage :=
  ⟨1, ⟨fun _ _ => False,fun _ _ h => h, fun _ h => h⟩, by decide⟩

private noncomputable def readArrow (k : Nat) : Arrow := by
  classical
  exact if h : ∃ u, StrictPresentation.arrowCode u = k then Classical.choose h
    else firstStage.prefixArrow

private theorem readArrow_onto (u : Arrow) : ∃ k, readArrow k = u := by
  classical
  have h : ∃ v, StrictPresentation.arrowCode v = StrictPresentation.arrowCode u := ⟨u,rfl⟩
  exact ⟨StrictPresentation.arrowCode u, by
    simp only [readArrow, dite_eq_left h]
    exact StrictPresentation.arrowCode_inj (Classical.choose_spec h)⟩

private theorem stages_onto (F : Stage) : ∃ k, targetStage (readArrow k) = F := by
  obtain ⟨k,hk⟩ := readArrow_onto F.prefixArrow
  exact ⟨k,by rw [hk]; cases F; rfl⟩

private theorem ex_index {I X : Type} (D : SigmaSpace X) (enum : Nat → I)
    (onto : ∀ i, ∃ k, enum k = i) {p : I → X → Prop} (hp : ∀ i, D.measurable (p i)) :
    D.measurable (fun x => ∃ i, p i x) := by
  apply D.congr (D.union (fun k => hp (enum k)))
  intro x
  constructor
  · exact fun ⟨k,hk⟩ => ⟨_,hk⟩
  · rintro ⟨i,hi⟩
    obtain ⟨k,rfl⟩ := onto i
    exact ⟨k,hi⟩

private theorem all_index {I X : Type} (D : SigmaSpace X) (enum : Nat → I)
    (onto : ∀ i, ∃ k, enum k = i) {p : I → X → Prop} (hp : ∀ i, D.measurable (p i)) :
    D.measurable (fun x => ∀ i, p i x) := by
  apply D.congr (D.allNat (fun k => hp (enum k)))
  intro x
  exact ⟨fun h i => by obtain ⟨k,rfl⟩ := onto i; exact h k, fun h k => h _⟩

theorem block_measurable (S : Sentences) (u : Arrow) (x : Nat) :
    baSpace.measurable (block S u x) := ScottTests.eval_measurable _ x Fin.elim0

theorem ideal_measurable (S : Sentences) (a : Nat) : baSpace.measurable (ideal S a) :=
  baSpace.union (fun x => baSpace.inter (measurable_order a x)
    (ex_index baSpace _ stages_onto (fun F => block_measurable S F.prefixArrow x)))

theorem difference_measurable (x d z : Nat) :
    baSpace.measurable (fun A => difference A x d z) :=
  baSpace.inter (baSpace.allNat (fun t => baSpace.iffSet (measurable_order z t)
    (baSpace.inter (measurable_order x t) (measurable_order d t))))
    (baSpace.allNat (fun t => baSpace.imp (measurable_order t x)
      (baSpace.imp (measurable_order t d) (baSpace.allNat (fun j => measurable_order t j)))))

theorem candidate_measurable (S : Sentences) : baSpace.measurable (candidate S) := by
  apply baSpace.inter
  · unfold RangeClass.maximalIdeal
    repeat' first
      | exact ideal_measurable S _
      | exact measurable_order _ _
      | exact baSpace.const False
      | apply baSpace.inter
      | apply baSpace.imp
      | apply baSpace.compl
      | apply baSpace.allNat <;> intro i
      | apply baSpace.union <;> intro i
  · apply baSpace.allNat; intro x
    apply baSpace.allNat; intro y
    apply all_index baSpace _ stages_onto; intro F
    apply baSpace.imp (block_measurable S F.prefixArrow x)
    apply baSpace.imp (ideal_measurable S y)
    apply baSpace.union; intro z
    apply baSpace.union; intro d
    apply baSpace.inter (ideal_measurable S z)
    apply baSpace.inter (measurable_order x z)
    apply baSpace.inter (measurable_order y z)
    apply baSpace.inter (difference_measurable x d z)
    exact ex_index baSpace readArrow readArrow_onto
      (fun u => baSpace.inter (baSpace.const (startsAt F u)) (block_measurable S u d))

private theorem allIso {A B : BACode} (e : BAIso A B) {p q : Nat → Prop}
    (h : ∀ x, p x ↔ q (e.f x)) : (∀ x, p x) ↔ (∀ y, q y) :=
  ⟨fun hp y => e.right_inv y ▸ (h _).mp (hp (e.g y)), fun hq _ => (h _).mpr (hq _)⟩

private theorem exIso {A B : BACode} (e : BAIso A B) {p q : Nat → Prop}
    (h : ∀ x, p x ↔ q (e.f x)) : (∃ x, p x) ↔ (∃ y, q y) :=
  ⟨fun ⟨_,hx⟩ => ⟨_,(h _).mp hx⟩, fun ⟨y,hy⟩ =>
    ⟨e.g y,(h _).mpr ((e.right_inv y).symm ▸ hy)⟩⟩

theorem block_iso (S : Sentences) {A B : BACode} (e : BAIso A B) (u : Arrow) (x : Nat) :
    block S u x A ↔ block S u (e.f x) B :=
  ScottTests.eval_iso e _ x _ _ (fun i => Fin.elim0 i)

theorem ideal_iso (S : Sentences) {A B : BACode} (e : BAIso A B) (a : Nat) :
    ideal S a A ↔ ideal S (e.f a) B :=
  exIso e (fun x => and_congr (e.order_iff a x) (exists_congr (fun F => block_iso S e F.prefixArrow x)))

theorem difference_iso {A B : BACode} (e : BAIso A B) (x d z : Nat) :
    difference A x d z ↔ difference B (e.f x) (e.f d) (e.f z) :=
  and_congr (allIso e (fun t => iff_congr (e.order_iff z t)
    (and_congr (e.order_iff x t) (e.order_iff d t))))
    (allIso e (fun t => imp_congr (e.order_iff t x) (imp_congr (e.order_iff t d)
      (allIso e (fun j => e.order_iff t j)))))

theorem candidate_iso (S : Sentences) {A B : BACode} (e : BAIso A B) :
    candidate S A ↔ candidate S B := by
  apply and_congr
  · unfold RangeClass.maximalIdeal
    repeat' first
      | exact ideal_iso S e _
      | exact e.order_iff _ _
      | exact Iff.rfl
      | apply and_congr
      | apply imp_congr
      | apply not_congr
      | apply allIso e <;> intro i
      | apply exIso e <;> intro i
  · apply allIso e; intro x
    apply allIso e; intro y
    apply forall_congr'; intro F
    apply imp_congr (block_iso S e _ x)
    apply imp_congr (ideal_iso S e y)
    apply exIso e; intro z
    apply exIso e; intro d
    exact and_congr (ideal_iso S e z) (and_congr (e.order_iff x z) (and_congr (e.order_iff y z)
      (and_congr (difference_iso e x d z) (exists_congr (fun u => and_congr Iff.rfl (block_iso S e u d))))))

/-- Prefix type after adjoining an exact transition factor. This is the
    local consequence of product additivity used by the recursion. -/
def LocalAdditivity (S : Sentences) (A : BACode) : Prop :=
  ∀ (F : Stage) (u : Arrow) (x d z : Nat), startsAt F u →
    block S F.prefixArrow x A → difference A x d z → block S u d A →
      block S (targetStage u).prefixArrow z A

structure Chain (S : Sentences) (A : BACode) where
  top : Nat → Nat
  stage : Nat → Stage
  arrow : Nat → Arrow
  part : Nat → Nat
  hasPrefix : ∀ k, block S (stage k).prefixArrow (top k) A
  nested : ∀ k, A.le (top k) (top (k+1))
  starts : ∀ k, startsAt (stage k) (arrow k)
  endsAt : ∀ k, targetStage (arrow k) = stage (k+1)
  isDifference : ∀ k, difference A (top k) (part k) (top (k+1))
  hasFactor : ∀ k, block S (arrow k) (part k) A
  cofinal : ∀ x, ideal S x A ↔ ∃ k, A.le x (top k)

private structure Node (S : Sentences) (A : BACode) where
  top : Nat
  stage : Stage
  type : block S stage.prefixArrow top A

noncomputable def chainOfCandidate {S : Sentences} {A : BACode}
    (h : candidate S A) (add : LocalAdditivity S A) : Chain S A := by
  classical
  have start : Nonempty (Node S A) := by
    obtain ⟨_,x,_,F,hF⟩ := h.1.1
    exact ⟨⟨x,F,hF⟩⟩
  have next (p : Node S A) (a : Nat) :
      ∃ (q : Node S A) (u : Arrow) (d : Nat), startsAt p.stage u ∧ targetStage u = q.stage ∧
      difference A p.top d q.top ∧ block S u d A ∧ A.le p.top q.top ∧
      (ideal S a A → A.le a q.top) := by
    have present : ideal S p.top A := ⟨p.top,A.boolean.refl _,p.stage,p.type⟩
    let y := if ideal S a A then a else p.top
    have hy : ideal S y A := by by_cases hh : ideal S a A <;> simp [y,hh,present]
    obtain ⟨z,d,_,hx,hyz,hd,u,hs,hb⟩ := h.2 p.top y p.stage p.type hy
    refine ⟨⟨z,targetStage u,add p.stage u p.top d z hs p.type hd hb⟩,u,d,hs,rfl,hd,hb,hx,?_⟩
    exact fun ha => by simpa only [y,ite_eq_left ha] using hyz
  let node : Nat → Node S A := Nat.rec (Classical.choice start)
    (fun a p => Classical.choose (next p a))
  have step (k : Nat) : ∃ (u : Arrow) (d : Nat), startsAt (node k).stage u ∧
      targetStage u = (node (k+1)).stage ∧ difference A (node k).top d (node (k+1)).top ∧
      block S u d A ∧ A.le (node k).top (node (k+1)).top ∧
      (ideal S k A → A.le k (node (k+1)).top) :=
    Classical.choose_spec (next (node k) k)
  let arr := fun k => Classical.choose (step k)
  let part := fun k => Classical.choose (Classical.choose_spec (step k))
  have spec k := Classical.choose_spec (Classical.choose_spec (step k))
  refine {
    top := fun k => (node k).top, stage := fun k => (node k).stage, arrow := arr, part := part
    hasPrefix := fun k => (node k).type
    starts := fun k => (spec k).1, endsAt := fun k => (spec k).2.1
    isDifference := fun k => (spec k).2.2.1
    hasFactor := fun k => (spec k).2.2.2.1
    nested := fun k => (spec k).2.2.2.2.1
    cofinal := ?_ }
  intro x
  exact ⟨fun hx => ⟨x+1,(spec x).2.2.2.2.2 hx⟩,
    fun ⟨k,hk⟩ => ⟨_,hk,(node k).stage,(node k).type⟩⟩

private theorem typed_arrow (F H : Stage) (u : Arrow) (hs : startsAt F u)
    (ht : targetStage u = H) : ∃ (v : Emb F.graph H.graph) (lt : F.size < H.size),
      Arrow.ofEmb v lt = u := by
  obtain ⟨a,F,ha⟩ := F
  obtain ⟨b,c,U,V,w,hw⟩ := u
  change Sigma.mk a F = Sigma.mk b U at hs
  cases hs
  cases ht
  exact ⟨w,hw,rfl⟩

/-- The stored transition arrow can be used with the chain's actual endpoint
    graph types, without making a new choice of finite labels. -/
theorem Chain.typed_transition {S A} (c : Chain S A) (k : Nat) :
    ∃ (u : Emb (c.stage k).graph (c.stage (k+1)).graph) (h : (c.stage k).size < (c.stage (k+1)).size),
      Arrow.ofEmb u h = c.arrow k :=
  typed_arrow _ _ _ (c.starts k) (c.endsAt k)

end FaithfulBorel.ExactRange

/-! ## The graph obtained as the direct limit of the recovered chain -/

namespace FaithfulBorel.StrictLimit

open StrictPresentation
open StrictForward

/-- The nonempty stages of a strict chain. An empty initial stage is
adjoined below. The original labeling at every stage remains available. -/
structure Chain where
  size : Nat → Nat
  positive : ∀ j, 0 < size j
  grow : ∀ j, size j < size (j+1)
  graph : (j : Nat) → StrictPresentation.Graph (size j)
  arrow : ∀ j, Emb (graph j) (graph (j+1))

def Chain.n (C : Chain) : Nat → Nat
  | 0 => 0
  | j+1 => C.size j

def Chain.stage (C : Chain) : (j : Nat) → StrictPresentation.Graph (C.n j)
  | 0 => ⟨fun _ _ => False, fun _ _ h => h, fun _ h => h⟩
  | j+1 => C.graph j

def Chain.step (C : Chain) : (j : Nat) → Emb (C.stage j) (C.stage (j+1))
  | 0 => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | j+1 => C.arrow j

theorem Chain.strict (C : Chain) : ∀ j, C.n j < C.n (j+1)
  | 0 => C.positive 0
  | j+1 => C.grow j

def Chain.stepArrow (C : Chain) (j : Nat) := Arrow.ofEmb (C.step j) (C.strict j)

private structure Perm (n : Nat) where
  f : Fin n → Fin n
  g : Fin n → Fin n
  left : ∀ x, g (f x) = x
  right : ∀ y, f (g y) = y

private def identity (n : Nat) : Perm n := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

private def exchange {n : Nat} (x y z : Fin n) :=
  if z = x then y else if z = y then x else z

private theorem involution {n : Nat} (x y z : Fin n) : exchange x y (exchange x y z) = z := by
  by_cases h : x = y
  · subst y; by_cases h : z = x <;> simp [exchange,h]
  · by_cases zx : z = x <;> by_cases zy : z = y <;> simp_all [exchange]

private def correct {n : Nat} (p : Perm n) (x y : Fin n) : Perm n where
  f i := exchange x y (p.f i)
  g i := p.g (exchange x y i)
  left i := by simp only [involution, p.left]
  right i := by simp only [p.right, involution]

/-- Extend a finite injective partial correspondence to a permutation.
Each transposition fixes all previously placed vertices. -/
private theorem extendPerm {a b : Nat} (h : a ≤ b) (u : Fin a → Fin b)
    (inj : ∀ i j, u i = u j → i = j) (old : Perm a) :
    ∃ p : Perm b, ∀ i, (p.f (u i)).val = (old.f i).val := by
  have place (k : Nat) (hk : k ≤ a) :
      ∃ p : Perm b, ∀ i : Fin a, i.val < k → (p.f (u i)).val = (old.f i).val := by
    induction k with
    | zero => exact ⟨identity b, fun _ hh => by omega⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih (by omega)
      let i : Fin a := ⟨k,by omega⟩
      let x := p.f (u i)
      let y : Fin b := ⟨(old.f i).val,Nat.lt_of_lt_of_le (old.f i).isLt h⟩
      refine ⟨correct p x y, ?_⟩
      intro j hj
      by_cases same : j = i
      · subst j
        simp [correct, exchange, x, y]
      · have before : j.val < k := by
          have eq (hjk : j.val = k) : j = i := Fin.ext hjk
          omega
        have hx : p.f (u j) ≠ x := by
          intro bad
          apply same
          apply inj
          simpa only [x,p.left] using congrArg p.g bad
        have hy : p.f (u j) ≠ y := by
          intro bad
          apply same
          have eq : old.f j = old.f i := Fin.ext ((hp j before).symm.trans (congrArg Fin.val bad))
          simpa only [old.left] using congrArg old.g eq
        simpa only [correct,exchange,ite_eq_right hx,ite_eq_right hy] using hp j before
  obtain ⟨p, hp⟩ := place a (Nat.le_refl _)
  exact ⟨p,fun i => hp i i.isLt⟩

private noncomputable def charts (C : Chain) : (j : Nat) → Perm (C.n j)
  | 0 => identity 0
  | j+1 => Classical.choose (extendPerm (Nat.le_of_lt (C.strict j))
      (C.step j).map (C.step j).injective (charts C j))

theorem Chain.index_bound (C : Chain) (j : Nat) : j ≤ C.n j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => have := C.strict j; omega

noncomputable def Chain.name (C : Chain) (j : Nat) := (charts C j).f
noncomputable def Chain.atName (C : Chain) (j : Nat) := (charts C j).g

theorem Chain.at_name (C : Chain) (j : Nat) (i : Fin (C.n j)) :
    C.atName j (C.name j i) = i := (charts C j).left i

theorem Chain.name_at (C : Chain) (j : Nat) (i : Fin (C.n j)) :
    C.name j (C.atName j i) = i := (charts C j).right i

theorem Chain.name_step (C : Chain) (j : Nat) (i : Fin (C.n j)) :
    (C.name (j+1) ((C.step j).map i)).val = (C.name j i).val :=
  Classical.choose_spec (extendPerm (Nat.le_of_lt (C.strict j))
    (C.step j).map (C.step j).injective (charts C j)) i

private def table (C : Chain) (j x y : Nat) : Prop :=
  ∃ i k : Fin (C.n j), (C.name j i).val = x ∧ (C.name j k).val = y ∧ (C.stage j).edge i k

private theorem table_at (C : Chain) (j : Nat) (i k : Fin (C.n j)) :
    table C j (C.name j i).val (C.name j k).val ↔ (C.stage j).edge i k := by
  constructor
  · rintro ⟨u,v,eu,ev,edge⟩
    have ru : u = i := by simpa only [C.at_name] using congrArg (C.atName j) (Fin.ext eu)
    have rv : v = k := by simpa only [C.at_name] using congrArg (C.atName j) (Fin.ext ev)
    exact ru ▸ rv ▸ edge
  · exact fun h => ⟨i,k,rfl,rfl,h⟩

private theorem table_step (C : Chain) (j x y : Nat) (hx : x < C.n j) (hy : y < C.n j) :
    table C j x y ↔ table C (j+1) x y := by
  let i := C.atName j ⟨x,hx⟩
  let k := C.atName j ⟨y,hy⟩
  have ix : (C.name j i).val = x := congrArg Fin.val (C.name_at _ _)
  have ky : (C.name j k).val = y := congrArg Fin.val (C.name_at _ _)
  have ix' := (C.name_step j i).trans ix
  have ky' := (C.name_step j k).trans ky
  exact (ix ▸ ky ▸ table_at C j i k).trans <|
    ((C.step j).induced i k).trans (ix' ▸ ky' ▸ (table_at C (j+1) _ _).symm)

theorem Chain.n_mono (C : Chain) {j l : Nat} (h : j ≤ l) : C.n j ≤ C.n l := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (C.strict _))

private theorem table_later (C : Chain) {j l : Nat} (hle : j ≤ l) (x y : Nat)
    (hx : x < C.n j) (hy : y < C.n j) : table C j x y ↔ table C l x y := by
  induction hle with
  | refl => exact Iff.rfl
  | step h ih =>
    exact ih.trans (table_step C _ x y (Nat.lt_of_lt_of_le hx (C.n_mono h)) (Nat.lt_of_lt_of_le hy (C.n_mono h)))

/-- A copy of the direct limit on the natural numbers. Every vertex and
edge is read at a finite stage. -/
noncomputable def Chain.limit (C : Chain) : FaithfulBorel.Graph where
  adj x y := ∃ j, table C j x y
  symm := by
    rintro x y ⟨j,i,k,hi,hk,e⟩
    exact ⟨j,k,i,hk,hi,(C.stage j).symm _ _ e⟩
  loopless := by
    rintro x ⟨j,i,k,hi,hk,e⟩
    have eq : i = k := by
      simpa only [C.at_name] using congrArg (C.atName j) (Fin.ext (hi.trans hk.symm))
    exact (C.stage j).loopless i (eq ▸ e)

theorem Chain.limit_at (C : Chain) (j : Nat) (i k : Fin (C.n j)) :
    (C.stage j).edge i k ↔ C.limit.adj (C.name j i).val (C.name j k).val := by
  constructor
  · exact fun h => ⟨j,(table_at _ _ _ _).mpr h⟩
  · rintro ⟨l,hl⟩
    apply (table_at _ _ _ _).mp
    rcases Nat.le_total j l with earlier | later
    · exact (table_later _ earlier _ _ (C.name j i).isLt (C.name j k).isLt).mpr hl
    · obtain ⟨u,v,hu,hv,e⟩ := hl
      have hu' := (C.name l u).isLt
      have hv' := (C.name l v).isLt
      exact (table_later _ later _ _ (hu ▸ hu') (hv ▸ hv')).mp ⟨u,v,hu,hv,e⟩

end FaithfulBorel.StrictLimit

namespace FaithfulBorel.StrictLimit

open StrictPresentation StrictForward OnePoint Regroup Collapse

private theorem restriction_edge (G : FaithfulBorel.Graph) {n : Nat} (i j : Fin n) :
    (restriction G n).edge i j ↔ G.adj i.val j.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ _ => exact Iff.rfl

private noncomputable def toNames (C : Chain) (j : Nat) :
    Emb (C.stage j) (restriction C.limit (C.n j)) where
  map := C.name j
  injective x y h := by simpa only [C.at_name] using congrArg (C.atName j) h
  induced x y := (C.limit_at j x y).trans (restriction_edge _ _ _).symm

private noncomputable def fromNames (C : Chain) (j : Nat) :
    Emb (restriction C.limit (C.n j)) (C.stage j) where
  map := C.atName j
  injective x y h := by simpa only [C.name_at] using congrArg (C.name j) h
  induced x y := (restriction_edge _ _ _).trans
    (by simpa only [C.name_at] using (C.limit_at j (C.atName j x) (C.atName j y)).symm)

/-- The finite relabelings by themselves never receive a monoid label.
Both crossing maps contain a strictly increasing stage transition. -/
private noncomputable def rise (C : Chain) (j : Nat) :=
  (C.step j).thenEmb (toNames C (j+1))

private noncomputable def fall (C : Chain) (j : Nat) :=
  (fromNames C j).thenEmb (C.step j)

private theorem emb_ext {a b : Nat} {U : StrictPresentation.Graph a} {V : StrictPresentation.Graph b}
    {f g : Emb U V} (h : ∀ i, f.map i = g.map i) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private theorem rise_fall (C : Chain) (j : Nat) :
    (rise C j).thenEmb (fall C (j+1)) = (C.step j).thenEmb (C.step (j+1)) := by
  apply emb_ext
  intro i
  exact congrArg (C.step (j+1)).map (C.at_name _ _)

private theorem fall_rise (C : Chain) (j : Nat) :
    (fall C j).thenEmb (rise C (j+1)) =
      inclusion C.limit (Nat.le_of_lt (Nat.lt_trans (C.strict j) (C.strict (j+1)))) := by
  apply emb_ext
  intro i
  apply Fin.ext
  exact (C.name_step _ _).trans ((C.name_step _ _).trans (congrArg Fin.val (C.name_at j i)))

private noncomputable def mixed (C : Chain) (j : Nat) : Arrow :=
  if j % 2 = 0 then .ofEmb (rise C j) (C.strict j) else .ofEmb (fall C j) (C.strict j)

private def pairCuts : Cuts := ⟨fun k => 2*k,rfl,fun _ => by omega⟩

private def shiftCuts : Cuts where
  atN
    | 0 => 0
    | k+1 => 2*k+1
  zero := rfl
  strict := by intro k; cases k <;> dsimp <;> omega

private def namedCuts (C : Chain) : Cuts where
  atN k := C.n (shiftCuts.atN k)
  zero := rfl
  strict k := Nat.lt_of_lt_of_le (C.strict _) (C.n_mono (shiftCuts.strict k))

private theorem chainBlocks {M : Type} [Add M] (T : Labels M) (C : Chain) (k : Nat) :
    blockLabel (fun j => T.tag (C.stepArrow j)) (pairCuts.atN k) (pairCuts.predLength k) =
    blockLabel (fun j => T.tag (mixed C j)) (pairCuts.atN k) (pairCuts.predLength k) := by
  have len : pairCuts.predLength k = 1 := by unfold Cuts.predLength pairCuts; dsimp; omega
  rw [len]
  change T.tag (C.stepArrow (2*k)) + T.tag (C.stepArrow (2*k+1)) =
    T.tag (mixed C (2*k)) + T.tag (mixed C (2*k+1))
  rw [mixed, ite_eq_left (show 2*k%2=0 by omega), mixed, ite_eq_right (show ¬ (2*k+1)%2=0 by omega)]
  unfold Chain.stepArrow
  rw [T.compose, T.compose, rise_fall]

private theorem namedBlocks {M : Type} [Add M] (T : Labels M) (C : Chain) (k : Nat) :
    blockLabel (fun j => T.tag (StrictForward.stepArrow C.limit j))
      ((namedCuts C).atN k) ((namedCuts C).predLength k) =
    blockLabel (fun j => T.tag (mixed C j)) (shiftCuts.atN k) (shiftCuts.predLength k) := by
  rw [block_span]
  simp only [Cuts.stop]
  cases k with
  | zero =>
    change T.tag (.ofEmb (inclusion C.limit (Nat.zero_le (C.n 1))) _) = T.tag (mixed C 0)
    rw [mixed, ite_eq_left (by decide : 0%2=0)]
    have eq : rise C 0 = inclusion C.limit (Nat.zero_le (C.n 1)) := emb_ext (fun i => Fin.elim0 i)
    rw [eq] <;> rfl
  | succ k =>
    have len : shiftCuts.predLength (k+1) = 1 := by unfold Cuts.predLength shiftCuts; dsimp; omega
    rw [len]
    change T.tag (.ofEmb (inclusion C.limit (a := _) (b := _) _) _) =
      T.tag (mixed C (2*k+1)) + T.tag (mixed C (2*k+1+1))
    rw [mixed, ite_eq_right (show ¬ (2*k+1)%2=0 by omega), mixed, ite_eq_left (show (2*k+1+1)%2=0 by omega)]
    rw [T.compose, fall_rise] <;> rfl

private def factorsOf (p : Nat → NormalFactor) : Family where
  carrier j := (p j).carrier
  le j := (p j).le
  zero j := (p j).zero
  one j := (p j).one

/-- Compare the chain sum with the sum for the standard exhaustion of
its graph on ℕ. The intermediate factors alternate between the original
and relabeled stages; every label is a strictly increasing embedding. -/
noncomputable def chainRefinement {M : Type} [Add M] {T : Labels M} {F : Factors}
    (D : FactorData T F) (C : Chain) (A : Family)
    (factor : ∀ j, Iso (factorOrder A j) (D.algebra (T.tag (C.stepArrow j)))) :
    CommonRefinement A (family F C.limit) := by
  let middle := factorsOf (fun j => D.arrow (mixed C j))
  let arrows := fun j => T.tag (mixed C j)
  have hm (j : Nat) : Iso (factorOrder middle j) (D.algebra (arrows j)) := D.identified _
  exact {
    middle := middle
    leftBlocks := pairCuts.partition, middleLeft := pairCuts.partition
    rightBlocks := (namedCuts C).partition, middleRight := shiftCuts.partition
    left := matchBlocks D.algebra D.plus A middle _ arrows _ _ factor hm (chainBlocks T C)
    right := matchBlocks D.algebra D.plus _ middle _ arrows _ _ (D.stage C.limit) hm (namedBlocks T C) }

noncomputable def chainSumIso {M : Type} [Add M] {T : Labels M} {F S : Factors}
    (D : FactorData T F) (LF : FactorLaws F) (LS : FactorLaws S)
    (C : Chain) (G : FaithfulBorel.Graph)
    (factor : ∀ j, Iso (factorOrder (family S G) j) (D.algebra (T.tag (C.stepArrow j)))) :
    BAIso (graphSum S LS G) (graphSum F LF C.limit) :=
  CommonRefinement.iso LS LF (chainRefinement D C (family S G) factor)

end FaithfulBorel.StrictLimit

namespace FaithfulBorel.Regroup
open OnePoint

/-- An existing Boolean algebra whose elements have exactly the
eventually zero or eventually one streams as their coordinates. -/
structure Presentation (A : BACode) (B : Family) where
  read : Nat → Stream B
  tail : ∀ x, Section (fun n => ((read x) n).val)
  onto : ∀ s : Stream B, Section (fun n => (s n).val) → ∃ x, read x = s
  inj : ∀ {x y}, read x = read y → x = y
  order_iff : ∀ x y, A.le x y ↔ ∀ n, B.le n ((read x) n).val ((read y) n).val

noncomputable def graphPresentation (F : Factors) (L : FactorLaws F) (G : Graph) :
    Presentation (graphSum F L G) (family F G) where
  read := present F G
  tail := present_tail F G
  onto := present_onto F G
  inj := present_inj F G
  order_iff _ _ := Iff.rfl

namespace Presentation

private noncomputable def write {A : BACode} {B : Family} (P : Presentation A B)
    (s : Stream B) (hs : Section (fun n => (s n).val)) := Classical.choose (P.onto s hs)

private theorem read_write {A : BACode} {B : Family} (P : Presentation A B)
    (s : Stream B) (hs : Section (fun n => (s n).val)) : P.read (write P s hs) = s :=
  Classical.choose_spec (P.onto s hs)

/-- Transfer two arbitrary presentations through a common refinement. -/
noncomputable def transferBetween {A T : BACode} {B U : Family} (P : Presentation A B)
    (Q : Presentation T U) (w : CommonRefinement B U) : BAIso A T := by
  let f := fun i => Q.write (applyBlocks w.right.backward (applyBlocks w.left.forward (P.read i)))
    (same_tail _ _ (same_tail _ _ (P.tail i)))
  let g := fun j => P.write (applyBlocks w.left.backward (applyBlocks w.right.forward (Q.read j)))
    (same_tail _ _ (same_tail _ _ (Q.tail j)))
  have hf (i : Nat) : Q.read (f i) = applyBlocks w.right.backward (applyBlocks w.left.forward (P.read i)) :=
    Q.read_write _ _
  have hg (j : Nat) : P.read (g j) = applyBlocks w.left.backward (applyBlocks w.right.forward (Q.read j)) :=
    P.read_write _ _
  refine ⟨f,g,?_,?_,?_⟩
  · intro i
    apply P.inj
    rw [hg, hf, reverse_apply _ _ w.right.right, reverse_apply _ _ w.left.left]
  · intro j
    apply Q.inj
    rw [hf, hg, reverse_apply _ _ w.left.right, reverse_apply _ _ w.right.left]
  · intro i j
    rw [P.order_iff, Q.order_iff]
    change streamLe B (P.read i) (P.read j) ↔ streamLe U (Q.read (f i)) (Q.read (f j))
    rw [hf, hf, apply_order w.right, reverse_apply _ _ w.right.right, reverse_apply _ _ w.right.right]
    exact apply_order w.left _ _

/-- Identify a candidate range algebra with an actual graph sum once
its cofinal difference factors furnish the source presentation. -/
noncomputable def isoOfRefinement {A : BACode} {B : Family} {F : Factors} {G : Graph}
    (p : Presentation A B) (L : FactorLaws F) (w : CommonRefinement B (family F G)) :
    BAIso A (graphSum F L G) :=
  p.transferBetween (graphPresentation F L G) w

end Presentation
end FaithfulBorel.Regroup

/-! ## Reconstructing an algebra from a cofinal chain in a maximal ideal -/

namespace FaithfulBorel.Exhaustion
open RelativePieces StrictPrincipal

noncomputable def top (A : BACode) : Nat :=
  Classical.choose (Classical.choose_spec A.boolean.bounds_complements)

theorem le_top (A : BACode) (x : Nat) : A.le x (top A) :=
  (Classical.choose_spec (Classical.choose_spec A.boolean.bounds_complements)).2.1 x

private theorem complement_exists (A : BACode) (x : Nat) : ∃ y, Piece A x y (top A) := by
  obtain ⟨y, hm, hj⟩ := (Classical.choose_spec (Classical.choose_spec A.boolean.bounds_complements)).2.2 x
  exact ⟨y,hj, fun t hx hy => (hm t).mpr ⟨hx,hy⟩⟩

noncomputable def neg (A : BACode) (x : Nat) := Classical.choose (complement_exists A x)
theorem neg_spec (A : BACode) (x : Nat) : Piece A x (neg A x) (top A) :=
  Classical.choose_spec (complement_exists A x)

/-- The maximal-ideal test implies that one side of every complementary
    pair lies in the ideal. -/
theorem ideal_or_neg {A : BACode} (I : Nat → Prop)
    (maximal : RangeClass.maximalIdeal (fun a b (B : BACode) => B.le a b) (fun a _ => I a) A)
    (x : Nat) : I x ∨ I (neg A x) := by
  by_cases hx : I x
  · exact Or.inl hx
  obtain ⟨p,hp,h⟩ := maximal.2.2.2.2 x hx
  have hj : IsJoin A.le x p (top A) := fun t => ⟨fun ht =>
    ⟨A.boolean.trans _ _ _ (le_top A _) ht, A.boolean.trans _ _ _ (le_top A _) ht⟩,
    fun ⟨h₁,h₂⟩ => h t h₁ h₂ _⟩
  exact Or.inr (maximal.2.1 _ _ hp (le_from_join hj (le_top A _) (neg_spec A x).comm.disjoint))

/-- P starts at zero. The n-th coordinate is the difference between
    P(n+1) and P(n). Nonzero coordinates ensure uniqueness at infinity. -/
structure Decomposition (A : BACode) where
  P : Nat → Nat
  coord : Nat → Nat
  start : P 0 = zero A
  split : ∀ n, Piece A (P n) (coord n) (P (n+1))
  nonzero : ∀ n, coord n ≠ zero A
  covers : ∀ x, ∃ n, A.le x (P n) ∨ A.le (neg A x) (P n)

namespace Decomposition
variable {A : BACode} (C : Decomposition A)

theorem mono {i j} (h : i ≤ j) : A.le (C.P i) (C.P j) := by
  induction h with
  | refl => exact A.boolean.refl _
  | step _ ih => exact A.boolean.trans _ _ _ ih (C.split _).lowers.1

theorem early {i j} (h : i < j) : A.le (C.coord i) (C.P j) :=
  A.boolean.trans _ _ _ (C.split i).lowers.2 (C.mono h)

theorem left_disjoint {x n} (hx : A.le x (C.P n)) : meet A x (C.coord n) = zero A := by
  have h := meet_le A x (C.coord n)
  exact A.boolean.antisymm _ _ ((C.split n).2 _ (A.boolean.trans _ _ _ h.1 hx) h.2) (zero_le ..)

theorem late {i j} (h : i ≤ j) : A.le (C.coord j) (neg A (C.P i)) :=
  le_from_join (neg_spec A _).1 (le_top A _)
    ((meet_comm A _ _).trans (C.left_disjoint (C.mono h)))

theorem zero_tail {x N} (hx : A.le x (C.P N)) {i} (hi : N ≤ i) :
    meet A x (C.coord i) = zero A := C.left_disjoint (A.boolean.trans _ _ _ hx (C.mono hi))

theorem one_tail {x N} (hx : A.le (neg A x) (C.P N)) {i} (hi : N ≤ i) :
    meet A x (C.coord i) = C.coord i := by
  have bound : A.le (C.coord i) x :=
    le_from_join (neg_spec A x).comm.1 (le_top A _) ((meet_comm A _ _).trans (C.zero_tail hx hi))
  exact (meet_comm A _ _).trans (meet_of_le A bound)

theorem coordinate_dense {x : Nat} (vanish : ∀ i, meet A x (C.coord i) = zero A) : x = zero A := by
  have hp (n : Nat) : meet A x (C.P n) = zero A := by
    induction n with
    | zero => rw [C.start, meet_comm, meet_of_le A (zero_le A _)]
    | succ n ih =>
      rw [← join_eq A (C.split n).1, dist, ih, vanish, join_zero_zero]
  obtain ⟨N,h | h⟩ := C.covers x
  · exact (meet_of_le A h).symm.trans (hp N)
  · exact False.elim (C.nonzero N ((C.one_tail h (Nat.le_refl _)).symm.trans (vanish N)))

theorem coordinate_order (x y : Nat) : A.le x y ↔
    ∀ n, A.le (meet A x (C.coord n)) (meet A y (C.coord n)) := by
  refine ⟨fun h n => meet_mono A h (A.boolean.refl _), fun h => ?_⟩
  have zeroDiff : meet A x (neg A y) = zero A := by
    apply C.coordinate_dense
    intro i
    let t := meet A (meet A x (neg A y)) (C.coord i)
    have bounds := meet_le A (meet A x (neg A y)) (C.coord i)
    have tx := A.boolean.trans _ _ _ bounds.1 (meet_le A x (neg A y)).1
    have tn := A.boolean.trans _ _ _ bounds.1 (meet_le A x (neg A y)).2
    have ty := A.boolean.trans _ _ _ (A.boolean.trans _ _ _
      ((mi A x _ _).mpr ⟨tx,bounds.2⟩) (h i)) (meet_le A y _).1
    exact A.boolean.antisymm _ _ ((neg_spec A y).2 t ty tn) (zero_le A _)
  exact le_from_join (neg_spec A y).comm.1 (le_top A _) zeroDiff

private noncomputable def finiteJoin (A : BACode) (v : Nat → Nat) : Nat → Nat
  | 0 => zero A
  | n+1 => join A (finiteJoin A v n) (v n)

private theorem different_coord {v : Nat → Nat} (hv : ∀ i, A.le (v i) (C.coord i))
    {i j} (hne : i ≠ j) : meet A (C.coord i) (v j) = zero A := by
  have m := meet_le A (C.coord i) (v j)
  have mj := A.boolean.trans _ _ _ m.2 (hv j)
  apply A.boolean.antisymm _ _ _ (zero_le A _)
  rcases Nat.lt_or_gt_of_ne hne with small | big
  · exact (C.split j).2 _ (A.boolean.trans _ _ _ m.1 (C.early small)) mj
  · exact (C.split i).2 _ (A.boolean.trans _ _ _ mj (C.early big)) m.1

private theorem read_finite_join {v : Nat → Nat} (hv : ∀ i, A.le (v i) (C.coord i))
    (n i : Nat) : meet A (C.coord i) (finiteJoin A v n) = if i<n then v i else zero A := by
  induction n with
  | zero => simp only [finiteJoin, Nat.not_lt_zero, ite_false, meet_comm A (C.coord i),
      meet_of_le A (zero_le A _)]
  | succ n ih =>
    rw [finiteJoin, dist, ih]
    by_cases eq : i = n
    · subst i
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), meet_comm,
        meet_of_le A (hv _), join_of_le A (zero_le A _)]
    · rw [C.different_coord hv eq, join_of_ge A (zero_le A _)]
      by_cases h : i < n <;> simp [h, show (i<n+1) ↔ i<n by omega]

/-- An eventually-bottom or eventually-top sequence of values in the
    component algebras has an antecedent. For a top tail, add the complement
    of the last finite prefix to the finite join of the specified coordinates. -/
theorem realize {v : Nat → Nat} (hv : ∀ i, A.le (v i) (C.coord i))
    (tail : ∃ N, (∀ i, N≤i → v i = zero A) ∨ (∀ i, N≤i → v i = C.coord i)) :
    ∃ x, ∀ i, meet A x (C.coord i) = v i := by
  obtain ⟨N,h | h⟩ := tail
  · refine ⟨finiteJoin A v N, fun i => ?_⟩
    rw [meet_comm, C.read_finite_join hv]
    split <;> first | rfl | exact (h i (by omega)).symm
  · refine ⟨join A (finiteJoin A v N) (neg A (C.P N)), fun i => ?_⟩
    rw [meet_comm, dist, C.read_finite_join hv]
    by_cases small : i < N
    · rw [ite_eq_left small]
      have eq : meet A (C.coord i) (neg A (C.P N)) = zero A := by
        have m := meet_le A (C.coord i) (neg A (C.P N))
        exact A.boolean.antisymm _ _ ((neg_spec A _).2 _ (A.boolean.trans _ _ _ m.1 (C.early small)) m.2)
          (zero_le A _)
      rw [eq, join_of_ge A (zero_le A _)]
    · have le : N ≤ i := Nat.le_of_not_lt small
      rw [ite_eq_right small, meet_of_le A (C.late le), join_of_le A (zero_le A _), h i le]

end Decomposition
end FaithfulBorel.Exhaustion

namespace FaithfulBorel.Exhaustion.Decomposition
open StrictPrincipal Collapse Regroup OnePoint

/-- Transport the coordinate restrictions to the chosen presentations of
    the factors. This identifies the entire Boolean algebra with the
    eventually-zero/one sequences on the cofinal chain of differences. -/
noncomputable def presentation {A : BACode} (C : Decomposition A) (X : Family)
    (factor : ∀ n, Iso (principal A (C.coord n)) (factorOrder X n)) : Presentation A X := by
  let coord (x n : Nat) : (principal A (C.coord n)).carrier :=
    ⟨meet A x (C.coord n), (meet_le ..).2⟩
  let read (x : Nat) : Stream X := fun n => (factor n).toFun (coord x n)
  have tail (x) : Section (fun n => (read x n).val) := by
    obtain ⟨N,h | h⟩ := C.covers x
    · refine ⟨0,Or.inl rfl,N,fun n hn => ?_⟩
      have hi : coord x n = (principal A (C.coord n)).bot := Subtype.ext (C.zero_tail h hn)
      exact congrArg Subtype.val ((congrArg (factor n).toFun hi).trans (factor n).bot)
    · refine ⟨1,Or.inr rfl,N,fun n hn => ?_⟩
      have hi : coord x n = (principal A (C.coord n)).top := Subtype.ext (C.one_tail h hn)
      exact congrArg Subtype.val ((congrArg (factor n).toFun hi).trans (factor n).top)
  have compare (x y : Nat) : A.le x y ↔ ∀ n, X.le n (read x n).val (read y n).val :=
    (C.coordinate_order x y).trans (forall_congr' fun n => (factor n).le_iff (coord x n) (coord y n))
  refine ⟨read, tail, ?_, ?_, compare⟩
  · intro s hs
    let v (i : Nat) := ((factor i).invFun (s i)).val
    have hv (i) : A.le (v i) (C.coord i) := ((factor i).invFun (s i)).property
    have vtail : ∃ N, (∀ i, N≤i → v i = zero A) ∨ (∀ i, N≤i → v i = C.coord i) := by
      obtain ⟨e,he,N,hn⟩ := hs
      refine ⟨N, ?_⟩
      rcases he with rfl | rfl
      · left
        intro i hi
        have hb : s i = (factorOrder X i).bot := Subtype.ext (hn i hi)
        exact congrArg Subtype.val ((congrArg (factor i).invFun hb).trans (factor i).symm.bot)
      · right
        intro i hi
        have hb : s i = (factorOrder X i).top := Subtype.ext (hn i hi)
        exact congrArg Subtype.val ((congrArg (factor i).invFun hb).trans (factor i).symm.top)
    obtain ⟨x,hx⟩ := C.realize hv vtail
    refine ⟨x,funext fun n => ?_⟩
    have e : coord x n = (factor n).invFun (s n) := Subtype.ext (hx n)
    exact (congrArg (factor n).toFun e).trans ((factor n).right (s n))
  · intro x y h
    have xy := (compare x x).mp (A.boolean.refl _)
    have yx := (compare y y).mp (A.boolean.refl _)
    apply A.boolean.antisymm _ _ ((compare x y).mpr ?_) ((compare y x).mpr ?_)
    · simpa only [← h] using xy
    · simpa only [h] using yx

end FaithfulBorel.Exhaustion.Decomposition

/-! ## Every algebra passing the test lies in the saturated range -/

namespace FaithfulBorel.StrictReconstruct

open StrictPresentation
open OnePoint Regroup StrictForward StrictPrincipal Collapse

/-- Recover finite graph stages with their *given* labeled arrows. -/
noncomputable def graphChain {S A} (c : ExactRange.Chain S A) : StrictLimit.Chain where
  size j := (c.stage j).size
  grow j := Classical.choose (Classical.choose_spec (c.typed_transition j))
  positive j := (c.stage j).pos
  graph j := (c.stage j).graph
  arrow j := Classical.choose (c.typed_transition j)

private theorem empty_arrow {F H : StrictPresentation.Graph 0} {n : Nat}
    {G : StrictPresentation.Graph n} (f : Emb F G) (g : Emb H G) (hn : 0<n) :
    Arrow.ofEmb f hn = Arrow.ofEmb g hn := by
  have hFG : F = H := by
    have edge : F.edge = H.edge := funext (fun i => Fin.elim0 i)
    cases F
    cases H
    cases edge
    rfl
  subst H
  have maps : f.map = g.map := funext (fun i => Fin.elim0 i)
  cases f
  cases g
  cases maps
  rfl

private theorem initial_arrow {S A} (c : ExactRange.Chain S A) :
    (graphChain c).stepArrow 0 = (c.stage 0).prefixArrow := empty_arrow _ _ _

private theorem later_arrow {S A} (c : ExactRange.Chain S A) (j : Nat) :
    (graphChain c).stepArrow (j+1) = c.arrow j :=
  Classical.choose_spec (Classical.choose_spec (c.typed_transition j))

private noncomputable def prefixUnit {S A} (c : ExactRange.Chain S A) : Nat → Nat
  | 0 => zero A
  | j+1 => c.top j

private def coordinate {S A} (c : ExactRange.Chain S A) : Nat → Nat
  | 0 => c.top 0
  | j+1 => c.part j

private theorem coordinateBlock {S A} (c : ExactRange.Chain S A) (j : Nat) :
    ExactRange.block S ((graphChain c).stepArrow j) (coordinate c j) A := by
  cases j with
  | zero => rw [initial_arrow]; exact c.hasPrefix 0
  | succ j => rw [later_arrow]; exact c.hasFactor j

private def normalized {F : Factors} (D : FactorData presentedLabels F) (C : StrictLimit.Chain) :
    Family where
  carrier j := (D.arrow (C.stepArrow j)).carrier
  le j := (D.arrow (C.stepArrow j)).le
  zero j := (D.arrow (C.stepArrow j)).zero
  one j := (D.arrow (C.stepArrow j)).one

private theorem nonzero_coordinate {A : BACode} {x : Nat} {B : Family} {j : Nat}
    (e : Iso (principal A x) (factorOrder B j)) : x ≠ zero A := by
  intro z
  have same : (principal A x).top = (principal A x).bot := Subtype.ext z
  have bad : (factorOrder B j).top = (factorOrder B j).bot :=
    e.top.symm.trans ((congrArg e.toFun same).trans e.bot)
  exact (by decide : (1:Nat) ≠ 0) (congrArg Subtype.val bad)

private noncomputable def decomposition {S A} (c : ExactRange.Chain S A)
    (hmax : RangeClass.maximalIdeal (fun a b (B : BACode) => B.le a b) (ExactRange.ideal S) A)
    (hn : ∀ j, coordinate c j ≠ zero A) : Exhaustion.Decomposition A where
  P := prefixUnit c
  coord := coordinate c
  start := rfl
  nonzero := hn
  split j := by
    cases j with
    | zero =>
      exact ⟨fun t => ⟨fun h => ⟨zero_le A _,h⟩,fun h => h.2⟩, fun _ h _ => h⟩
    | succ j =>
      exact ⟨(c.isDifference j).1, fun i a b => (c.isDifference j).2 i a b _⟩
  covers x := by
    rcases Exhaustion.ideal_or_neg (fun z => ExactRange.ideal S z A) hmax x with h | h
    · obtain ⟨j,hj⟩ := (c.cofinal _).mp h
      exact ⟨j+1, Or.inl hj⟩
    · obtain ⟨j,hj⟩ := (c.cofinal _).mp h
      exact ⟨j+1, Or.inr hj⟩

/-- Every algebra passing the exact range criterion is isomorphic to the
one-point sum of the graph obtained as its labeled direct limit. -/
theorem candidate_to_satRange {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) (S : ExactRange.Sentences) (A : BACode)
    (spec : ∀ u x, ExactRange.block S u x A ↔
      Nonempty (Iso (principal A x) (D.algebra (label u))))
    (add : ExactRange.LocalAdditivity S A) (h : ExactRange.candidate S A) :
    SatImage BAEq (graphSum F L) (fun _ => True) A := by
  let c := ExactRange.chainOfCandidate h add
  let C := graphChain c
  let X := normalized D C
  have realized (j : Nat) : Iso (factorOrder X j) (D.algebra (label (C.stepArrow j))) :=
    D.identified (C.stepArrow j)
  let principalIso' (j : Nat) : Iso (principal A (coordinate c j)) (factorOrder X j) :=
    (Classical.choice ((spec _ _).mp (coordinateBlock c j))).trans (realized j).symm
  let exhaustion := decomposition c h.1 (fun j => nonzero_coordinate (principalIso' j))
  let p : Presentation A X := exhaustion.presentation X principalIso'
  have ref := StrictLimit.chainRefinement D C X realized
  exact ⟨C.limit, trivial, ⟨(p.isoOfRefinement L ref).symm⟩⟩

end FaithfulBorel.StrictReconstruct

/-! ## Every graph sum passes the test -/

namespace FaithfulBorel.ExactImage

open OnePoint Collapse StrictForward StrictPrincipal
open ExactRange (Stage Sentences)
open StrictPresentation (Arrow Emb label)

/-- Characterization by the chosen Scott sentences of the concrete
    countable algebras realizing the strict-arrow labels. -/
def ScottSpec {F : Factors} (D : FactorData presentedLabels F) (S : Sentences) : Prop :=
  ∀ (a : Arrow) (x : Nat) (A : BACode), ExactRange.block S a x A ↔
    Nonempty (Iso (principal A x) (D.algebra (label a)))

theorem piece_iff {A : BACode} {x d z} :
    ExactRange.difference A x d z ↔ RelativePieces.Piece A x d z :=
  ⟨fun h => ⟨h.1,fun t ht hd => h.2 t ht hd (zero A)⟩,
    fun h => ⟨h.1,fun t ht hd j => A.boolean.trans _ _ _ (h.2 t ht hd) (zero_le A j)⟩⟩

private theorem empty_ext {b} {H : StrictPresentation.Graph b}
    (p q : Emb ExactRange.emptyGraph H) : p = q := by
  have he : p.map = q.map := funext (fun i => Fin.elim0 i)
  cases p; cases q; cases he; rfl

private theorem prefix_sum (F : Stage) (u : Arrow) (hs : ExactRange.startsAt F u) :
    label F.prefixArrow + label u = label (ExactRange.targetStage u).prefixArrow := by
  obtain ⟨a,P,hp⟩ := F
  obtain ⟨b,c,U,V,v,hv⟩ := u
  change Sigma.mk a P = Sigma.mk b U at hs
  cases hs
  let initial : Stage := ⟨a,P,hp⟩
  let last : Stage := ⟨c,V,by omega⟩
  change label (Arrow.ofEmb initial.prefixArrow.map hp) + label (.ofEmb v hv) =
    label (Arrow.ofEmb last.prefixArrow.map last.pos)
  refine (StrictPresentation.label_compose (F := ExactRange.emptyGraph) (U := P)
    (H := V) initial.prefixArrow.map v hp hv).trans ?_
  exact congrArg (fun w : Emb ExactRange.emptyGraph V => label (.ofEmb w last.pos))
    (empty_ext (initial.prefixArrow.map.thenEmb v) last.prefixArrow.map)

theorem localAdditivity {F : Factors} (D : FactorData presentedLabels F) {S : Sentences}
    (sc : ScottSpec D S) (A : BACode) : ExactRange.LocalAdditivity S A := by
  intro st u x d z hs hx hp hd
  obtain ⟨left⟩ := (sc _ _ _).mp hx
  obtain ⟨right⟩ := (sc _ _ _).mp hd
  apply (sc _ _ _).mpr
  have full := ((piece_iff.mp hp).iso.trans (left.prod right)).trans (D.plus _ _)
  exact ⟨(prefix_sum st u hs) ▸ full⟩

def bounded (F : Factors) (L : FactorLaws F) (G : Graph) (x : Nat) : Prop :=
  ∃ n, (graphSum F L G).le x (intervalTop F G 0 n)

private def prefixStage (G : Graph) (n : Nat) (hn : 0 < n) : Stage := ⟨n,restriction G n,hn⟩

private theorem prefixLabel (G : Graph) {n : Nat} (hn : 0 < n) :
    span presentedLabels G 0 n hn = label (prefixStage G n hn).prefixArrow := by
  have h := empty_ext (inclusion G (Nat.zero_le n)) (prefixStage G n hn).prefixArrow.map
  exact congrArg (fun v => label (Arrow.ofEmb v hn)) h

private noncomputable def prefIso {F : Factors} (D : FactorData presentedLabels F) (L : FactorLaws F)
    (G : Graph) (n : Nat) (hn : 0 < n) :
    Iso (principal (graphSum F L G) (intervalTop F G 0 n)) (D.algebra (label (prefixStage G n hn).prefixArrow)) :=
  prefixLabel G hn ▸ intervalIso D L G 0 n hn

/-- A positive-length prefix type cannot contain arbitrary far-out stages:
    factor rigidity would make their arrow labels divide this one prefix. -/
theorem typed_bounded {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) {S : Sentences} (sc : ScottSpec D S) (rigid : FactorRigidity D)
    (G : Graph) {x : Nat} {st : Stage} (type : ExactRange.block S st.prefixArrow x (graphSum F L G)) :
    bounded F L G x := by
  let A := graphSum F L G
  rcases boundedPrefix_or_containsTail F L G x with bound | ⟨N,tail⟩
  · exact bound
  · let j := max N st.size
    let stage := intervalTop F G j (j+1)
    have below : A.le stage x := tail j (Nat.le_max_left _ _)
    obtain ⟨r,⟨split⟩⟩ := split_principal A below
    obtain ⟨source⟩ := (sc _ _ _).mp type
    let step := intervalIso D L G j (j+1) (Nat.lt_succ_self j)
    obtain ⟨z,hz⟩ := rigid st.prefixArrow (.ofEmb (inclusion G (Nat.le_succ j)) (Nat.lt_succ_self j))
      A r ((source.symm.trans split).trans (step.prod (ident _)))
    have bounds := StrictPresentation.Detection.divisor_bounds
      (f := st.prefixArrow) (g := .ofEmb (inclusion G (Nat.le_succ j)) (Nat.lt_succ_self j)) z hz
    have bad : j+1 ≤ st.size := bounds.2
    have le : st.size ≤ j := Nat.le_max_right _ _
    omega

theorem ideal_iff_bounded {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) {S : Sentences} (sc : ScottSpec D S) (rigid : FactorRigidity D)
    (G : Graph) (x : Nat) : ExactRange.ideal S x (graphSum F L G) ↔ bounded F L G x := by
  let A := graphSum F L G
  constructor
  · rintro ⟨p,hp,st,ht⟩
    obtain ⟨n,hn⟩ := typed_bounded D L sc rigid G ht
    exact ⟨n,A.boolean.trans _ _ _ hp hn⟩
  · rintro ⟨n,hn⟩
    let r := n+1
    have hr : 0 < r := Nat.zero_lt_succ n
    exact ⟨intervalTop F G 0 r,A.boolean.trans _ _ _ hn (StrictLadder.prefix_mono F L G (Nat.le_succ n)),
      prefixStage G r hr, (sc _ _ _).mpr ⟨prefIso D L G r hr⟩⟩

/-- Elements of finite support form a proper maximal ideal. If p has an
    eventually-one tail, adjoining the complementary finite prefix covers
    every coordinate and therefore generates the whole algebra. -/
theorem bounded_maximal (F : Factors) (L : FactorLaws F) (G : Graph) :
    RangeClass.maximalIdeal (fun a b (B : BACode) => B.le a b)
      (fun a _ => bounded F L G a) (graphSum F L G) := by
  let A := graphSum F L G
  let q := fun n => intervalTop F G 0 n
  let v := fun p => canonicalCatalog.val (index canonicalCatalog F graphPrefix G p)
  have mem (p i) := enum_mem (valid_unbounded canonicalCatalog F graphPrefix) G p i
  have self (n) : bounded F L G (q n) := ⟨n,A.boolean.refl _⟩
  refine ⟨⟨q 0,self 0⟩,?_,?_,?_,?_⟩
  · rintro a b ⟨n,hn⟩ hab
    exact ⟨n,A.boolean.trans _ _ _ hab hn⟩
  · rintro a b ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨q (max n m),self _,A.boolean.trans _ _ _ hn (StrictLadder.prefix_mono F L G (Nat.le_max_left _ _)),
      A.boolean.trans _ _ _ hm (StrictLadder.prefix_mono F L G (Nat.le_max_right _ _))⟩
  · have sec : Section (fun _ => 1) := ⟨1,Or.inr rfl,0,fun _ _ => rfl⟩
    obtain ⟨one,read,_⟩ := section_has_unique_name canonicalCatalog F graphPrefix G _
      sec (fun i => F.one_mem i (graphPrefix G i))
    refine ⟨one,?_⟩
    rintro ⟨n,hn⟩
    have h10 := hn n
    change F.le n (graphPrefix G n) (v one n) (v (q n) n) at h10
    have a1 : v one n = 1 := congrFun read n
    have a0 : v (q n) n = 0 := by simpa [intervalBit,q,v] using intervalTop_at F G 0 n n
    rw [a1,a0] at h10
    have eq := (L n (graphPrefix G n)).antisymm (F.one_mem _ _) (F.zero_mem _ _) h10
      ((L _ _).lower (F.one_mem _ _))
    exact (by decide : (1 : Nat) ≠ 0) eq
  · intro p outside
    rcases boundedPrefix_or_containsTail F L G p with finite | ⟨n,tail⟩
    · exact (outside finite).elim
    · refine ⟨q n,self n,?_⟩
      intro t hpt hqt u i
      have upper : F.le i (graphPrefix G i) 1 (v t i) := by
        by_cases h : i < n
        · have h1 : v (q n) i = 1 := by simpa [v,q,intervalBit,h] using intervalTop_at F G 0 n i
          exact h1 ▸ hqt i
        · have h1 : v (intervalTop F G i (i+1)) i = 1 := by
            simpa [v,intervalBit] using intervalTop_at F G i (i+1) i
          exact h1 ▸ (A.boolean.trans _ _ _ (tail i (Nat.le_of_not_lt h)) hpt) i
      exact (L i (graphPrefix G i)).trans (mem u i) (F.one_mem _ _) (mem t i)
        ((L _ _).upper (mem u i)) upper

/-- Each actual graph sum satisfies the exact Scott-sentence range criterion.
    The complement becomes an exact arrow factor after adding one more stage. -/
theorem candidate_of_graphSum {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) (real : StrictLadder.Realization D) {S : Sentences} (sc : ScottSpec D S)
    (G : Graph) : ExactRange.candidate S (graphSum F L G) := by
  let A := graphSum F L G
  let q := fun n => intervalTop F G 0 n
  have idealBound (x) := ideal_iff_bounded D L sc real.divisor G x
  constructor
  · simpa only [RangeClass.maximalIdeal,idealBound] using bounded_maximal F L G
  · intro x y st hx hy
    obtain ⟨i,hi⟩ := typed_bounded D L sc real.divisor G hx
    obtain ⟨j,hj⟩ := (idealBound _).mp hy
    let n := max st.size (max i j) + 1
    have hsn : st.size < n := by dsimp [n]; omega
    have hn : 0 < n := by dsimp [n]; omega
    have xin : A.le x (q n) := A.boolean.trans _ _ _ hi
      (StrictLadder.prefix_mono F L G (by dsimp [n]; omega))
    have yin : A.le y (q n) := A.boolean.trans _ _ _ hj
      (StrictLadder.prefix_mono F L G (by dsimp [n]; omega))
    let d := RelativePieces.difference A xin
    have df := RelativePieces.difference_spec A xin
    let s := intervalTop F G n (n+1)
    have step := StrictLadder.prefix_piece F L G (Nat.le_succ n)
    have both := RelativePieces.Piece.combine df step
    let z := q (n+1)
    let r := join A d s
    have boundz : ExactRange.ideal S z A := (idealBound _).mpr ⟨n+1,A.boolean.refl _⟩
    have nxt : A.le (q n) z := step.lowers.1
    refine ⟨z,r,boundz,A.boolean.trans _ _ _ xin nxt,A.boolean.trans _ _ _ yin nxt,
      piece_iff.mpr both.1,?_⟩
    obtain ⟨old⟩ := (sc _ _ _).mp hx
    let T := prefixStage G n hn
    let first := prefIso D L G n hn
    let corner := (first.symm.trans df.iso).trans (old.prod (ident (principal A d)))
    obtain ⟨v,⟨inside⟩⟩ := StrictCoherence.extend_remainder real.R st.prefixArrow.map T.prefixArrow.map
      (inclusion G (Nat.le_succ n)) st.pos hsn (Nat.lt_succ_self n) (principal A d) corner
    let a := Arrow.ofEmb v (Nat.lt_trans hsn (Nat.lt_succ_self n))
    refine ⟨a,rfl,(sc a r A).mpr ⟨?_⟩⟩
    exact (both.2.iso.trans ((ident (principal A d)).prod (intervalIso D L G n (n+1) (Nat.lt_succ_self n)))).trans inside

end FaithfulBorel.ExactImage

/-! ## Choosing the Boolean factors of the reduction -/

namespace FaithfulBorel.RealizationTable
open OnePoint StrictForward Collapse StrictCoherence

/-- Input from the rigid Ketonen theorem, with a fixed countable presentation
    of each positive arrow factor. The constants 0 and 1 name its endpoints. -/
structure RigidRealization extends RigidFamily where
  arrow : StrictPresentation.Arrow → NormalFactor
  ops : ∀ f, FactorOps (arrow f).carrier (arrow f).le
  identifies : ∀ f, Iso (arrow f).order (algebra (StrictPresentation.label f))

private theorem agree_bits (G H : Graph) (qs : List (Nat × Nat)) :
    edgeBits G qs = edgeBits H qs → ∀ z ∈ qs, G.adj z.1 z.2 ↔ H.adj z.1 z.2 := by
  classical
  induction qs with
  | nil => simp
  | cons ab qs ih =>
    obtain ⟨a,b⟩ := ab
    intro h
    simp only [edgeBits] at h
    have head : G.adj a b ↔ H.adj a b := by
      by_cases hg : G.adj a b <;> by_cases hh : H.adj a b <;> simp_all <;> omega
    have tail : edgeBits G qs = edgeBits H qs := by
      by_cases hg : G.adj a b <;> simp_all <;> omega
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact head
    · exact ih tail z hz

private theorem equal_restriction {G H : Graph} {n : Nat} (h : graphPrefix G n = graphPrefix H n)
    (m : Nat) (hm : m ≤ n+1) : restriction G m = restriction H m := by
  cases m with
  | zero => rfl
  | succ m =>
    have edge : (fun i j : Fin (m+1) => G.adj i.val j.val) = (fun i j : Fin (m+1) => H.adj i.val j.val) := by
      funext i j
      apply propext
      apply agree_bits G H (prefixQuestions (n+1)) h (i.val,j.val)
      apply List.mem_flatMap.mpr
      refine ⟨i.val, List.mem_range.mpr (Nat.lt_of_lt_of_le i.isLt hm), ?_⟩
      exact List.mem_map.mpr ⟨j.val, List.mem_range.mpr (Nat.lt_of_lt_of_le j.isLt hm), rfl⟩
    have ext (U V : StrictPresentation.Graph (m+1)) (e : U.edge = V.edge) : U=V := by
      cases U; cases V; cases e; rfl
    exact ext _ _ edge

private theorem arrow_ext {a b} {F F' : StrictPresentation.Graph a} {H H' : StrictPresentation.Graph b}
    {f : StrictPresentation.Emb F H} {g : StrictPresentation.Emb F' H'} {h : a<b}
    (eF : F=F') (eH : H=H') (eq : ∀ i, f.map i = g.map i) :
    StrictPresentation.Arrow.ofEmb f h = .ofEmb g h := by
  subst F'; subst H'
  have he : f = g := by cases f; cases g; congr; exact funext eq
  rw [he]

private theorem same_step {G H : Graph} {n : Nat} (h : graphPrefix G n = graphPrefix H n) :
    stepArrow G n = stepArrow H n :=
  arrow_ext (equal_restriction h n (by omega)) (equal_restriction h (n+1) (by omega)) (fun _ => rfl)

private def empty : Graph := ⟨fun _ _ => False, fun h => h, fun _ h => h⟩

/-- Read the finite labeled inclusion from the adjacency-table code. For
    unused codes a default supplies an entry. It is never selected by a graph. -/
noncomputable def readStep (n c : Nat) : StrictPresentation.Arrow := by
  classical
  exact if h : ∃ G, graphPrefix G n = c then stepArrow (Classical.choose h) n else stepArrow empty n

theorem readStep_spec (G : Graph) (n : Nat) : readStep n (graphPrefix G n) = stepArrow G n := by
  have ex : ∃ H, graphPrefix H n = graphPrefix G n := ⟨G,rfl⟩
  simp only [readStep, dite_eq_left ex]
  exact same_step (Classical.choose_spec ex)

noncomputable def table (R : RigidRealization) : Factors where
  carrier n c := (R.arrow (readStep n c)).carrier
  le n c := (R.arrow (readStep n c)).le
  zero_mem n c := (R.arrow (readStep n c)).zero
  one_mem n c := (R.arrow (readStep n c)).one

noncomputable def laws (R : RigidRealization) : FactorLaws (table R) :=
  fun n c => R.ops (readStep n c)

noncomputable def data (R : RigidRealization) : FactorData presentedLabels (table R) where
  algebra := R.algebra
  plus := R.plus
  arrow := R.arrow
  identified := R.identifies
  stage G n := by
    change Iso (R.arrow (readStep n (graphPrefix G n))).order (R.algebra (StrictPresentation.label (stepArrow G n)))
    rw [readStep_spec]
    exact R.identifies _

end FaithfulBorel.RealizationTable

/-! ## Applying the rigid Ketonen theorem to the concrete countable conical monoid -/

namespace FaithfulBorel.KetonenInterface

open Collapse OnePoint StrictForward StrictPrincipal RealizationTable

/-- Operations of a countable Boolean algebra on its original carrier. An
injection into Nat witnesses countability and also permits finite algebras. -/
structure CountableBoolean (A : Collapse.Order) where
  code : A.carrier → Nat
  inj : ∀ {x y}, code x = code y → x = y
  inf : A.carrier → A.carrier → A.carrier
  sup : A.carrier → A.carrier → A.carrier
  neg : A.carrier → A.carrier
  bounds : Bounds A
  refl : ∀ x, A.le x x
  trans : ∀ {x y z}, A.le x y → A.le y z → A.le x z
  meet : ∀ x y z, A.le z (inf x y) ↔ A.le z x ∧ A.le z y
  join : ∀ x y z, A.le (sup x y) z ↔ A.le x z ∧ A.le y z
  meet_neg : ∀ x, inf x (neg x) = A.bot
  join_neg : ∀ x, sup x (neg x) = A.top
  distribute : ∀ x y z, inf x (sup y z) = sup (inf x y) (inf x z)

/-- A principal ideal of a countable Boolean algebra, with its inherited order. -/
abbrev below {A : Collapse.Order} (C : CountableBoolean A) (p : A.carrier) : Collapse.Order where
  carrier := {x : A.carrier // A.le x p}
  le x y := A.le x.val y.val
  bot := ⟨A.bot,C.bounds.lower _⟩
  top := ⟨p,C.refl p⟩

/-- The second factor in an arbitrary bounded-order product presentation is
isomorphic to a principal ideal of the Boolean algebra being split. Thus the
remainder theorem need only be assumed for genuine Boolean factors. -/
def factorIsPrincipal {A B : Collapse.Order} (CA : CountableBoolean A) (CB : CountableBoolean B)
    (E : Collapse.Order) (e : Iso B (product A E)) :
    Iso (below CB (e.invFun (A.bot,E.top))) E := by
  let p := e.invFun (A.bot,E.top)
  have upperE (t : E.carrier) : E.le t E.top := by
    have h := (e.le_iff _ _).mp (CB.bounds.upper (e.invFun (A.bot,t)))
    rw [e.right, e.top] at h
    exact h.2
  have fst (x : (below CB p).carrier) : (e.toFun x.val).1 = A.bot := by
    have h := (e.le_iff x.val p).mp x.property
    change (product A E).le (e.toFun x.val) (e.toFun (e.invFun (A.bot,E.top))) at h
    rw [e.right] at h
    exact CA.bounds.anti _ _ h.1 (CA.bounds.lower _)
  let f (x : (below CB p).carrier) := (e.toFun x.val).2
  let g (t : E.carrier) : (below CB p).carrier := ⟨e.invFun (A.bot,t), by
    apply (e.le_iff _ _).mpr
    change (product A E).le (e.toFun (e.invFun (A.bot,t))) (e.toFun (e.invFun (A.bot,E.top)))
    rw [e.right,e.right]
    exact ⟨CA.refl _,upperE t⟩⟩
  refine ⟨f,g,?_,?_,?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    have h : (A.bot,(e.toFun x.val).2) = e.toFun x.val := Prod.ext (fst x).symm rfl
    exact (congrArg e.invFun h).trans (e.left _)
  · intro t
    exact congrArg Prod.snd (e.right (A.bot,t))
  · intro x y
    refine ⟨fun h => ((e.le_iff _ _).mp h).2, ?_⟩
    intro h
    exact (e.le_iff _ _).mpr ⟨by rw [fst x,fst y]; exact CA.refl _,h⟩
  · exact congrArg Prod.snd e.bot
  · exact congrArg Prod.snd (e.right (A.bot,E.top))

/-- The portion of Theorem 2.1 used in Sections 3 and 4. The quantified extra factor is an
actual principal ideal of B_b. The unused absorption algebra is omitted. -/
structure TheoremTwoOne (M : Type) [Add M] [Zero M] where
  algebra : M → Collapse.Order
  boolean : ∀ m, CountableBoolean (algebra m)
  zero_trivial : (algebra 0).bot = (algebra 0).top
  product_iso : ∀ a b, Iso (product (algebra a) (algebra b)) (algebra (a+b))
  separates : ∀ {a b}, Iso (algebra a) (algebra b) → a = b
  principal_remainder : ∀ {a b}, a ≠ 0 → b ≠ 0 → ∀ p : (algebra b).carrier,
    Iso (algebra b) (product (algebra a) (below (boolean b) p)) →
    ∃ t, a+t=b ∧ ∀ s, s ≠ 0 →
      Nonempty (Iso (product (below (boolean b) p) (algebra s)) (algebra (t+s)))

theorem order_remainder {M : Type} [Add M] [Zero M] (K : TheoremTwoOne M) {a b : M}
    (ha : a ≠ 0) (hb : b ≠ 0) (E : Collapse.Order)
    (e : Iso (K.algebra b) (product (K.algebra a) E)) :
    ∃ t, a+t=b ∧ ∀ s, s ≠ 0 → Nonempty (Iso (product E (K.algebra s)) (K.algebra (t+s))) := by
  let u := factorIsPrincipal (K.boolean a) (K.boolean b) E e
  have v := e.trans ((ident _).prod u.symm)
  obtain ⟨t,ht,stable⟩ := K.principal_remainder ha hb _ v
  refine ⟨t,ht,?_⟩
  intro s hs
  obtain ⟨w⟩ := stable s hs
  exact ⟨(u.symm.prod (ident _)).trans w⟩

private theorem all_bot {A : Collapse.Order} (C : CountableBoolean A) (h : A.bot=A.top)
    (a : A.carrier) : a=A.bot := C.bounds.anti _ _ (h.symm ▸ C.bounds.upper a) (C.bounds.lower a)

private def trivialIso {A B : Collapse.Order} (CA : CountableBoolean A) (CB : CountableBoolean B)
    (ha : A.bot = A.top) (hb : B.bot = B.top) : Iso A B where
  toFun _ := B.bot
  invFun _ := A.bot
  left x := (all_bot CA ha x).symm
  right x := (all_bot CB hb x).symm
  le_iff x y := iff_of_true (by rw [all_bot CA ha x]; exact CA.bounds.lower _) (CB.refl _)
  bot := rfl
  top := hb

theorem positive_nondegenerate {M : Type} [Add M] [Zero M] (K : TheoremTwoOne M) {a : M} (h : a ≠ 0) :
    (K.algebra a).bot ≠ (K.algebra a).top :=
  fun he => h (K.separates (trivialIso (K.boolean a) (K.boolean 0) he K.zero_trivial))

/- Normalize a positive factor by naming its endpoints 0 and 1 and
shifting the original countable injection by two at all other elements. -/
private noncomputable def write {A : Collapse.Order} (C : CountableBoolean A) (x : A.carrier) :
    Nat := by classical exact if x=A.bot then 0 else if x=A.top then 1 else C.code x + 2

private theorem write_bot {A : Collapse.Order} (C : CountableBoolean A) :
    write C A.bot = 0 := by simp [write]
private theorem write_top {A : Collapse.Order} (C : CountableBoolean A) (h : A.bot ≠ A.top) :
    write C A.top = 1 := by simp [write,Ne.symm h]

private theorem write_inj {A : Collapse.Order} (C : CountableBoolean A) {x y} :
    write C x = write C y → x = y := by
  classical
  intro h
  by_cases x₀ : x=A.bot <;> by_cases y₀ : y=A.bot <;>
    by_cases x₁ : x=A.top <;> by_cases y₁ : y=A.top <;>
    simp_all [write] <;> first | apply C.inj; omega | omega

private noncomputable def read {A : Collapse.Order} (C : CountableBoolean A) (n : Nat) :
    A.carrier := by
  classical
  exact if h : ∃ x, write C x=n then Classical.choose h else A.bot

private theorem read_write {A : Collapse.Order} (C : CountableBoolean A) (x : A.carrier) :
    read C (write C x) = x := by
  have h : ∃ y, write C y = write C x := ⟨x,rfl⟩
  simp only [read,dite_eq_left h]
  exact write_inj C (Classical.choose_spec h)

private theorem write_read {A : Collapse.Order} (C : CountableBoolean A) {n} (h : ∃ x,write C x=n) :
    write C (read C n) = n := by obtain ⟨x,rfl⟩ := h; rw [read_write]

private theorem read_zero {A : Collapse.Order} (C : CountableBoolean A) :
    read C 0 = A.bot := (write_bot C) ▸ read_write C A.bot
private theorem read_one {A : Collapse.Order} (C : CountableBoolean A) (h : A.bot ≠ A.top) :
    read C 1 = A.top := (write_top C h) ▸ read_write C A.top

noncomputable def normalize {A : Collapse.Order} (C : CountableBoolean A) (h : A.bot ≠ A.top) :
    NormalFactor where
  carrier n := ∃ x, write C x=n
  le n m := A.le (read C n) (read C m)
  zero := ⟨A.bot,write_bot C⟩
  one := ⟨A.top,write_top C h⟩

noncomputable def normalizeIso {A : Collapse.Order} (C : CountableBoolean A) (h : A.bot ≠ A.top) :
    Iso (normalize C h).order A where
  toFun x := read C x.val
  invFun x := ⟨write C x,x,rfl⟩
  left x := Subtype.ext (write_read C x.property)
  right x := read_write C x
  le_iff _ _ := Iff.rfl
  bot := read_zero C
  top := read_one C h

noncomputable def normalizeOps {A : Collapse.Order} (C : CountableBoolean A) (h : A.bot ≠ A.top) :
    FactorOps (normalize C h).carrier (normalize C h).le := by
  let w := write C
  let r := read C
  have rw' (x) : r (w x) = x := read_write C x
  have wr (n) (hn : (normalize C h).carrier n) : w (r n) = n := write_read C hn
  have w0 : w A.bot = 0 := write_bot C
  have w1 : w A.top = 1 := write_top C h
  have r0 : r 0 = A.bot := read_zero C
  have r1 : r 1 = A.top := read_one C h
  have il {x y} (p : A.le x y) : C.inf x y = x :=
    C.bounds.anti _ _ (((C.meet x y _).mp (C.refl _)).1) ((C.meet x y _).mpr ⟨C.refl _,p⟩)
  have ir {x y} (p : A.le y x) : C.inf x y = y :=
    C.bounds.anti _ _ (((C.meet x y _).mp (C.refl _)).2) ((C.meet x y _).mpr ⟨p,C.refl _⟩)
  have jl {x y} (p : A.le y x) : C.sup x y = x :=
    C.bounds.anti _ _ ((C.join x y _).mpr ⟨C.refl _,p⟩) (((C.join x y _).mp (C.refl _)).1)
  have jr {x y} (p : A.le x y) : C.sup x y = y :=
    C.bounds.anti _ _ ((C.join x y _).mpr ⟨p,C.refl _⟩) (((C.join x y _).mp (C.refl _)).2)
  have neg0 : C.neg A.bot = A.top :=
    (jr (C.bounds.lower (C.neg A.bot))).symm.trans (C.join_neg A.bot)
  have neg1 : C.neg A.top = A.bot :=
    (ir (C.bounds.upper (C.neg A.top))).symm.trans (C.meet_neg A.top)
  refine {
    inf := fun a b => w (C.inf (r a) (r b))
    sup := fun a b => w (C.sup (r a) (r b))
    neg := fun a => w (C.neg (r a))
    inf_mem := fun _ _ => ⟨_,rfl⟩, sup_mem := fun _ _ => ⟨_,rfl⟩, neg_mem := fun _ => ⟨_,rfl⟩,
    refl := fun _ => C.refl _, trans := fun _ _ _ hab hbc => C.trans hab hbc,
    antisymm := fun {a b} ha hb hab hba => (wr a ha).symm.trans
      ((congrArg w (C.bounds.anti _ _ hab hba)).trans (wr b hb)),
    lower := ?_, upper := ?_, inf_iff := ?_, sup_iff := ?_, inf_neg := ?_, sup_neg := ?_,
    distrib := ?_, inf_bits := ?_, sup_bits := ?_, neg_zero := ?_, neg_one := ?_ }
  · intro a _
    change A.le (r 0) (r a)
    rw [r0]
    exact C.bounds.lower _
  · intro a _
    change A.le (r a) (r 1)
    rw [r1]
    exact C.bounds.upper _
  · intro a b t _ _ _
    change A.le (r t) (r (w (C.inf (r a) (r b)))) ↔ _
    rw [rw']
    exact C.meet _ _ _
  · intro a b t _ _ _
    change A.le (r (w (C.sup (r a) (r b)))) (r t) ↔ _
    rw [rw']
    exact C.join _ _ _
  · intro a _
    change w (C.inf (r a) (r (w (C.neg (r a))))) = 0
    rw [rw',C.meet_neg,w0]
  · intro a _
    change w (C.sup (r a) (r (w (C.neg (r a))))) = 1
    rw [rw',C.join_neg,w1]
  · intro a b c _ _ _
    simp only [rw',C.distribute]
  · rintro e f (rfl | rfl) (rfl | rfl)
    · simp only [r0, il (C.refl A.bot), w0]; rfl
    · simp only [r0,r1,il (C.bounds.lower A.top),w0]; rfl
    · simp only [r1,r0,ir (C.bounds.lower A.top),w0]; rfl
    · simp only [r1,il (C.refl A.top),w1]; rfl
  · rintro e f (rfl | rfl) (rfl | rfl)
    · simp only [r0,jl (C.refl A.bot),w0]; rfl
    · simp only [r0,r1,jr (C.bounds.lower A.top),w1]; rfl
    · simp only [r1,r0,jl (C.bounds.lower A.top),w1]; rfl
    · simp only [r1,jl (C.refl A.top),w1]; rfl
  · simp only [r0,neg0,w1]
  · simp only [r1,neg1,w0]

/-- Construct the exact realization interface used in the Borel reduction
from the supplied rigid-family theorem. This bridge does not construct the
rigid family itself. -/
noncomputable def realization (K : TheoremTwoOne StrictPresentation.Presented) : RigidRealization where
  algebra := K.algebra
  plus := K.product_iso
  reflect := K.separates
  remainder := order_remainder K
  arrow f := normalize (K.boolean _) (positive_nondegenerate K (StrictPresentation.label_ne_zero f))
  ops f := normalizeOps (K.boolean _) (positive_nondegenerate K (StrictPresentation.label_ne_zero f))
  identifies f := normalizeIso (K.boolean _) (positive_nondegenerate K (StrictPresentation.label_ne_zero f))

/-- Named external input: the required conclusions of the rigid Ketonen
theorem for any countable commutative conical monoid. -/
def RigidKetonen : Prop :=
  ∀ (M : Type) [Add M] [Zero M],
    (∀ a b c : M, (a+b)+c=a+(b+c)) → (∀ a b : M, a+b=b+a) →
    (∀ a : M, 0+a=a) → (∀ a : M, a+0=a) →
    (∀ a b : M, a+b=0 → a=0 ∧ b=0) →
    (∃ enum : Nat → M, ∀ x, ∃ n, enum n=x) → Nonempty (TheoremTwoOne M)

/-- Discharge all monoid hypotheses of Section 2 with properties of the
concrete strict presentation and obtain the family needed by the coding. -/
theorem onStrict (ketonen : RigidKetonen) : Nonempty RigidRealization := by
  obtain ⟨K⟩ := ketonen StrictPresentation.Presented StrictPresentation.add_assoc
    StrictPresentation.add_comm StrictPresentation.zero_add StrictPresentation.add_zero
    StrictPresentation.conical ⟨StrictPresentation.enumerate,StrictPresentation.enumerate_surjective⟩
  exact ⟨realization K⟩

end FaithfulBorel.KetonenInterface

/-! ## Composition of faithful reductions through graphs -/

namespace FaithfulBorel

/- The projection of an isomorphism-witness relation can be analytic without
   being Borel. We isolate the classical separation theorem used below. -/
structure Witness where
  target : BACode
  source : Graph
  f : Nat → Nat
  g : Nat → Nat

inductive WitnessCylinder : (Witness → Prop) → Prop where
  | source (p) (hp : graphSpace.measurable p) : WitnessCylinder (fun w => p w.source)
  | target (p) (hp : baSpace.measurable p) : WitnessCylinder (fun w => p w.target)
  | forward (i j : Nat) : WitnessCylinder (fun w => w.f i = j)
  | backward (i j : Nat) : WitnessCylinder (fun w => w.g i = j)

def witnessSpace := SigmaSpace.generated WitnessCylinder
def project (p : Witness → Prop) (B : BACode) := ∃ w, p w ∧ w.target = B

/-- The instance of Lusin's analytic separation theorem used for composition:
    disjoint projections of Borel sets in this product have a Borel separator. -/
def ProjectionSeparation : Prop :=
  ∀ p q, witnessSpace.measurable p → witnessSpace.measurable q →
    (∀ B, project p B → project q B → False) →
    ∃ s, baSpace.measurable s ∧ (∀ B, project p B → s B) ∧ (∀ B, project q B → ¬ s B)

def witnesses (F : Graph → BACode) (w : Witness) : Prop :=
  (∀ i, w.g (w.f i) = i) ∧ (∀ i, w.f (w.g i) = i) ∧
    ∀ i j, (F w.source).le i j ↔ w.target.le (w.f i) (w.f j)

private theorem witnesses_measurable {F : Graph → BACode} (hF : SigmaSpace.Map graphSpace baSpace F) :
    witnessSpace.measurable (witnesses F) := by
  have hf i j : witnessSpace.measurable (fun w => w.f i = j) :=
    SigmaSpace.ofAtom (.forward i j)
  have hg i j : witnessSpace.measurable (fun w => w.g i = j) :=
    SigmaSpace.ofAtom (.backward i j)
  apply witnessSpace.inter
  · apply witnessSpace.allNat
    intro i
    apply witnessSpace.congr (witnessSpace.union (fun j => witnessSpace.inter (hf i j) (hg j i)))
    exact fun w => ⟨fun ⟨_, e, h⟩ => e.symm ▸ h, fun h => ⟨_, rfl, h⟩⟩
  apply witnessSpace.inter
  · apply witnessSpace.allNat
    intro i
    apply witnessSpace.congr (witnessSpace.union (fun j => witnessSpace.inter (hg i j) (hf j i)))
    exact fun w => ⟨fun ⟨_, e, h⟩ => e.symm ▸ h, fun h => ⟨_, rfl, h⟩⟩
  apply witnessSpace.allNat
  intro i
  apply witnessSpace.allNat
  intro j
  apply witnessSpace.iffSet
  · exact SigmaSpace.ofAtom (.source _ (hF _ (measurable_order i j)))
  have ht a b : witnessSpace.measurable (fun w => w.target.le a b) :=
    SigmaSpace.ofAtom (.target _ (measurable_order a b))
  apply witnessSpace.congr (witnessSpace.union (fun a => witnessSpace.union (fun b =>
    witnessSpace.inter (hf i a) (witnessSpace.inter (hf j b) (ht a b)))))
  exact fun w => ⟨fun ⟨_, _, e, d, h⟩ => e.symm ▸ d.symm ▸ h, fun h => ⟨_, _, rfl, rfl, h⟩⟩

private theorem project_iff (F : Graph → BACode) (p : Graph → Prop) (B : BACode) :
    project (fun w => p w.source ∧ witnesses F w) B ↔ SatImage BAEq F p B := by
  constructor
  · rintro ⟨w, ⟨h, h₁, h₂, h₃⟩, rfl⟩
    exact ⟨_, h, ⟨⟨_, _, h₁, h₂, h₃⟩⟩⟩
  · rintro ⟨G, h, ⟨i⟩⟩
    exact ⟨⟨B, G, i.f, i.g⟩, ⟨h, i.left_inv, i.right_inv, i.order_iff⟩, rfl⟩

/-- Saturated images of invariant Borel subclasses are Borel under a faithful
    reduction. The only descriptive-set-theoretic input here is separation. -/
theorem saturated_subclass_measurable (sep : ProjectionSeparation) {F : Graph → BACode}
    (hF : IsFaithfulReduction graphSpace baSpace GraphEq BAEq F)
    {p : Graph → Prop} (hp : graphSpace.measurable p)
    (invariant : ∀ G H, GraphEq G H → p G → p H) :
    baSpace.measurable (SatImage BAEq F p) := by
  classical
  let good := fun w : Witness => p w.source ∧ witnesses F w
  let bad := fun w : Witness => (¬ p w.source) ∧ witnesses F w
  have hgood : witnessSpace.measurable good :=
    witnessSpace.inter (SigmaSpace.ofAtom (.source _ hp)) (witnesses_measurable hF.borel)
  have hbad : witnessSpace.measurable bad :=
    witnessSpace.inter (SigmaSpace.ofAtom (.source _ (graphSpace.compl hp))) (witnesses_measurable hF.borel)
  have disjoint : ∀ B, project good B → project bad B → False := by
    intro B a b
    obtain ⟨G, hg, ⟨i⟩⟩ := (project_iff F p B).mp a
    obtain ⟨H, hh, ⟨j⟩⟩ := (project_iff F (fun G => ¬ p G) B).mp b
    exact hh (invariant _ _ ((hF.iso_iff _ _).mpr ⟨i.trans j.symm⟩) hg)
  obtain ⟨s, hs, hpos, hneg⟩ := sep good bad hgood hbad disjoint
  apply baSpace.congr (baSpace.inter hF.range_borel hs)
  intro B
  constructor
  · rintro ⟨⟨G, _, i⟩, h⟩
    by_cases hG : p G
    · exact ⟨G, hG, i⟩
    · exact False.elim (hneg B ((project_iff F (fun T => ¬ p T) B).mpr ⟨G, hG, i⟩) h)
  · intro h
    obtain ⟨G, hG, i⟩ := h
    exact ⟨⟨G, trivial, i⟩, hpos B ((project_iff F p B).mpr ⟨G, hG, i⟩)⟩

theorem completeness_of_graph_reduction (graphs : FaithfullyBorelComplete graphSpace GraphEq)
    (sep : ProjectionSeparation) {F : Graph → BACode}
    (hF : IsFaithfulReduction graphSpace baSpace GraphEq BAEq F) :
    FaithfullyBorelComplete baSpace BAEq := by
  intro K
  obtain ⟨g, hg⟩ := graphs K
  refine ⟨fun x => F (g x), ⟨fun p hp => hg.borel _ (hF.borel p hp),
    fun x y => (hg.iso_iff x y).trans (hF.iso_iff _ _), ?_⟩⟩
  let p := SatImage GraphEq g (fun _ => True)
  have invariant : ∀ G H, GraphEq G H → p G → p H := by
    rintro G H ⟨i⟩ ⟨x, _, ⟨j⟩⟩
    exact ⟨x, trivial, ⟨j.trans i⟩⟩
  apply baSpace.congr (saturated_subclass_measurable sep hF hg.range_borel invariant)
  intro B
  constructor
  · rintro ⟨G, ⟨x, _, i⟩, ⟨j⟩⟩
    obtain ⟨k⟩ := (hF.iso_iff _ _).mp i
    exact ⟨x, trivial, ⟨k.trans j⟩⟩
  · rintro ⟨x, _, i⟩
    exact ⟨g x, ⟨x, trivial, ⟨⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩⟩⟩, i⟩

end FaithfulBorel

/-! ## The faithful graph reduction and the completeness theorem -/

namespace FaithfulBorel
open OnePoint StrictForward StrictPrincipal RealizationTable Collapse

/-- Scott's isomorphism theorem, specialized to countable Boolean order
    presentations (finite presentations are allowed). -/
def ScottPrinciple : Prop :=
  ∀ N : NormalFactor, FactorOps N.carrier N.le → ∃ φ : ScottTests.OrderFormula 0,
    ∀ (A : BACode) (x : Nat), ScottTests.eval φ A x Fin.elim0 ↔
      Nonempty (Iso (principal A x) N.order)

private theorem get_tests (scott : ScottPrinciple) (R : RigidRealization) :
    ∃ S : ExactRange.Sentences, ExactImage.ScottSpec (data R) S := by
  let chooseTest (f : StrictPresentation.Arrow) := scott (R.arrow f) (R.ops f)
  refine ⟨fun f => Classical.choose (chooseTest f), ?_⟩
  intro f x A
  apply (Classical.choose_spec (chooseTest f) A x).trans
  exact ⟨fun ⟨i⟩ => ⟨i.trans (R.identifies f)⟩, fun ⟨i⟩ => ⟨i.trans (R.identifies f).symm⟩⟩

theorem exact_range_iff {F : Factors} (D : FactorData presentedLabels F) (L : FactorLaws F)
    (rigid : StrictLadder.Realization D) {S : ExactRange.Sentences} (types : ExactImage.ScottSpec D S)
    (A : BACode) :
    ExactRange.candidate S A ↔ SatImage BAEq (graphSum F L) (fun _ => True) A := by
  constructor
  · exact StrictReconstruct.candidate_to_satRange D L S A (fun u x => types u x A)
      (ExactImage.localAdditivity D types A)
  · rintro ⟨G,_,⟨e⟩⟩
    exact (ExactRange.candidate_iso S e).mp (ExactImage.candidate_of_graphSum D L rigid types G)

/-- Section 4. The graph map is explicitly the one-point sum. Its two
    isomorphism implications and its Borel saturated range are conclusions. -/
theorem graph_reduction_of_rigid_realization (R : RigidRealization) (scott : ScottPrinciple) :
    IsFaithfulReduction graphSpace baSpace GraphEq BAEq (graphSum (table R) (laws R)) := by
  let D := data R
  let L := laws R
  let real : StrictLadder.Realization D := ⟨R.reflect,R.remainder⟩
  obtain ⟨S,hs⟩ := get_tests scott R
  refine ⟨graphSum_borel _ _, ?_, ?_⟩
  · intro G H
    exact ⟨fun ⟨e⟩ => ⟨graphSumIso D L e⟩, fun ⟨e⟩ => ⟨StrictLadder.strict_reflect D L real e⟩⟩
  · exact baSpace.congr (ExactRange.candidate_measurable S) (exact_range_iff D L real hs)

/-- Theorem 1.1 relative to the rigid realization of Section 2 and the
    explicitly indicated background results in descriptive set theory. -/
theorem booleanAlgebras_faithfullyBorelComplete_of_rigidKetonen
    (ketonen : Nonempty RigidRealization) (scott : ScottPrinciple)
    (graphs : FaithfullyBorelComplete graphSpace GraphEq) (separation : ProjectionSeparation) :
    FaithfullyBorelComplete baSpace BAEq := by
  obtain ⟨R⟩ := ketonen
  exact completeness_of_graph_reduction graphs separation (graph_reduction_of_rigid_realization R scott)

end FaithfulBorel

/-! ## Building an isomorphism by countable back-and-forth -/

namespace FaithfulBorel.ScottBackForth

open Collapse

/-- Finite tuple correspondences, with a one-element extension in each
direction. Tuple repetitions are permitted, so equality is an atomic test. -/
structure TupleSystem (X Y : Order) where
  rel : {n : Nat} → (Fin n → X.carrier) → (Fin n → Y.carrier) → Prop
  empty : rel (n := 0) Fin.elim0 Fin.elim0
  atomic : ∀ {n} {a : Fin n → X.carrier} {b : Fin n → Y.carrier}, rel a b → ∀ i j,
    (a i = a j ↔ b i = b j) ∧ (X.le (a i) (a j) ↔ Y.le (b i) (b j))
  forth : ∀ {n} {a : Fin n → X.carrier} {b : Fin n → Y.carrier}, rel a b →
    ∀ x, ∃ y, rel (Fin.cases x a) (Fin.cases y b)
  back : ∀ {n} {a : Fin n → X.carrier} {b : Fin n → Y.carrier}, rel a b →
    ∀ y, ∃ x, rel (Fin.cases x a) (Fin.cases y b)

private structure Node {X Y : Order} (s : TupleSystem X Y) where
  n : Nat
  a : Fin n → X.carrier
  b : Fin n → Y.carrier
  ok : s.rel a b

private def present {X Y s} (c : @Node X Y s) (x : X.carrier) (y : Y.carrier) : Prop :=
  ∃ i, c.a i = x ∧ c.b i = y

private theorem extend {X Y : Order} (s : TupleSystem X Y) (c : Node s)
    (x : X.carrier) (y : Y.carrier) :
    ∃ d : Node s, (∀ u v, present c u v → present d u v) ∧
      (∃ v, present d x v) ∧ (∃ u, present d u y) := by
  obtain ⟨v,h₁⟩ := s.forth c.ok x
  obtain ⟨u,h₂⟩ := s.back h₁ y
  let d : Node s := ⟨c.n+2,Fin.cases u (Fin.cases x c.a),Fin.cases y (Fin.cases v c.b),h₂⟩
  refine ⟨d,?_,⟨v,⟨(0 : Fin (c.n+1)).succ,rfl,rfl⟩⟩,⟨u,⟨0,rfl,rfl⟩⟩⟩
  rintro _ _ ⟨i, rfl, rfl⟩
  exact ⟨i.succ.succ,rfl,rfl⟩

/-- The union of a countable back-and-forth chain is a bijective order
isomorphism. The order-theoretic extrema are preserved by uniqueness. -/
noncomputable def build {X Y : Order} (s : TupleSystem X Y)
    (ex : Nat → X.carrier) (ey : Nat → Y.carrier)
    (ontox : ∀ x, ∃ i, ex i = x) (ontoy : ∀ y, ∃ i, ey i = y)
    (hx : StrictPrincipal.Bounds X) (hy : StrictPrincipal.Bounds Y) : Iso X Y := by
  let state : Nat → Node s := Nat.rec ⟨0,Fin.elim0,Fin.elim0,s.empty⟩
    (fun n c => Classical.choose (extend s c (ex n) (ey n)))
  have step (n : Nat) :
      (∀ x y, present (state n) x y → present (state (n+1)) x y) ∧
      (∃ y, present (state (n+1)) (ex n) y) ∧ (∃ x, present (state (n+1)) x (ey n)) :=
    Classical.choose_spec (extend s (state n) (ex n) (ey n))
  have lift {i j : Nat} (h : i ≤ j) {x y} (m : present (state i) x y) : present (state j) x y := by
    induction h with
    | refl => exact m
    | step _ ih => exact (step _).1 _ _ ih
  let matched := fun x y => ∃ n, present (state n) x y
  have totalX (x) : ∃ y, matched x y := by
    obtain ⟨i,rfl⟩ := ontox x
    obtain ⟨y,h⟩ := (step i).2.1
    exact ⟨y,i+1,h⟩
  have totalY (y) : ∃ x, matched x y := by
    obtain ⟨i,rfl⟩ := ontoy y
    obtain ⟨x,h⟩ := (step i).2.2
    exact ⟨x,i+1,h⟩
  have compare {x y u v} (m : matched x y) (n : matched u v) :
      (x = u ↔ y = v) ∧ (X.le x u ↔ Y.le y v) := by
    obtain ⟨i,mi⟩ := m
    obtain ⟨j,mj⟩ := n
    obtain ⟨p,rfl,rfl⟩ := lift (Nat.le_max_left i j) mi
    obtain ⟨q,rfl,rfl⟩ := lift (Nat.le_max_right i j) mj
    exact s.atomic (state (max i j)).ok p q
  let f := fun x => Classical.choose (totalX x)
  let g := fun y => Classical.choose (totalY y)
  have hf (x) : matched x (f x) := Classical.choose_spec (totalX x)
  have hg (y) : matched (g y) y := Classical.choose_spec (totalY y)
  exact StrictPrincipal.fromOrder hx hy f g
    (fun x => (compare (hg (f x)) (hf x)).1.mpr rfl)
    (fun y => (compare (hf (g y)) (hg y)).1.mp rfl)
    (fun x u => (compare (hf x) (hf u)).2)

end FaithfulBorel.ScottBackForth

/-! ## Scott sentences for the fixed countable Boolean factors -/

namespace FaithfulBorel.ScottConstruction

open Collapse StrictForward StrictPrincipal ScottTests

/-- Semantics of an infinitary order formula on an arbitrary carrier. -/
def holds {n : Nat} (O : Order) (p : OrderFormula n) (v : Fin n → O.carrier) : Prop :=
  match p with
  | .eqVar i j => v i = v j
  | .leVar i j => O.le (v i) (v j)
  | .neg p => ¬ holds O p v
  | .conj p => ∀ k, holds O (p k) v
  | .ex p => ∃ a, holds O p (Fin.cases a v)

private theorem transport_holds {O T : Order} (e : Iso O T) {n : Nat} (p : OrderFormula n) :
    ∀ (v : Fin n → O.carrier) (w : Fin n → T.carrier), (∀ i, e.toFun (v i) = w i) →
    (holds O p v ↔ holds T p w) := by
  induction p with
  | eqVar i j =>
    intro v w hv
    change v i = v j ↔ w i = w j
    rw [← hv i,← hv j]
    exact ⟨congrArg _,fun h => by simpa only [e.left] using congrArg e.invFun h⟩
  | leVar i j =>
    intro v w hv
    change O.le (v i) (v j) ↔ T.le (w i) (w j)
    rw [← hv i,← hv j]
    exact e.le_iff _ _
  | neg p ih => exact fun v w h => not_congr (ih v w h)
  | conj p ih => exact fun v w h => forall_congr' (fun k => ih k v w h)
  | ex p ih =>
    intro v w h
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨e.toFun a,(ih _ _ (Fin.cases rfl h)).mp ha⟩
    · rintro ⟨b,hb⟩
      exact ⟨e.invFun b,(ih _ _ (Fin.cases (e.right b) h)).mpr hb⟩

theorem principal_holds {n : Nat} (p : OrderFormula n) (A : BACode) (x : Nat) :
    ∀ (v : Fin n → (principal A x).carrier) (w : Fin n → Nat), (∀ i, (v i).val = w i) →
    (holds (principal A x) p v ↔ eval p A x w) := by
  induction p with
  | eqVar i j =>
    intro v w h
    change v i = v j ↔ w i = w j
    rw [← h i,← h j]
    exact ⟨congrArg Subtype.val,Subtype.ext⟩
  | leVar i j =>
    intro v w h
    change A.le (v i).val (v j).val ↔ A.le (w i) (w j)
    rw [h i,h j]
  | neg p ih => exact fun v w h => not_congr (ih v w h)
  | conj p ih => exact fun v w h => forall_congr' (fun k => ih k v w h)
  | ex p ih =>
    intro v w h
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a.val,a.property,(ih _ _ (Fin.cases rfl h)).mp ha⟩
    · rintro ⟨b,hb,hp⟩
      exact ⟨⟨b,hb⟩,(ih _ _ (Fin.cases rfl h)).mpr hp⟩

private def truth {n : Nat} : OrderFormula n := .neg (.ex (.neg (.eqVar 0 0)))

private theorem true_holds {O : Order} {n} (v : Fin n → O.carrier) : holds O truth v :=
  fun ⟨_,h⟩ => h rfl

private def both {n} (p q : OrderFormula n) : OrderFormula n :=
  .conj (fun i => if i = 0 then p else q)

private theorem both_iff {O : Order} {n} (p q : OrderFormula n) (v : Fin n → O.carrier) :
    holds O (both p q) v ↔ holds O p v ∧ holds O q v := by
  change (∀ i : Nat, holds O (if i=0 then p else q) v) ↔ _
  exact ⟨fun h => ⟨by simpa using h 0,by simpa using h 1⟩,
    fun ⟨hp,hq⟩ i => by split <;> assumption⟩

private def implies {n} (p q : OrderFormula n) : OrderFormula n := .neg (both p (.neg q))

private theorem implies_iff {O : Order} {n} (p q : OrderFormula n) (v : Fin n → O.carrier) :
    holds O (implies p q) v ↔ (holds O p v → holds O q v) := by
  classical
  change (¬ holds O (both p (.neg q)) v) ↔ _
  rw [both_iff]
  change (¬ (holds O p v ∧ ¬ holds O q v)) ↔ _
  simp

private def univ {n} (p : OrderFormula (n+1)) : OrderFormula n := .neg (.ex (.neg p))

private theorem univ_iff {O : Order} {n} (p : OrderFormula (n+1)) (v : Fin n → O.carrier) :
    holds O (univ p) v ↔ ∀ a, holds O p (Fin.cases a v) := by
  classical
  change (¬ ∃ a, ¬ holds O p (Fin.cases a v)) ↔ _
  simp

private def close : {n : Nat} → OrderFormula n → OrderFormula 0
  | 0,p => p
  | _+1,p => close (univ p)

private theorem close_iff {O : Order} {n} (p : OrderFormula n) :
    holds O (close p) Fin.elim0 ↔ ∀ v, holds O p v := by
  induction n with
  | zero =>
    exact ⟨fun h v => (funext (fun i => Fin.elim0 i) : Fin.elim0 = v) ▸ h,fun h => h _⟩
  | succ n ih =>
    change holds O (close (univ p)) _ ↔ _
    rw [ih]
    constructor
    · intro h v
      have eq : Fin.cases (v 0) (fun i => v i.succ) = v :=
        funext (Fin.cases rfl (fun _ => rfl))
      exact eq ▸ (univ_iff p _).mp (h (fun i => v i.succ)) (v 0)
    · exact fun h v => (univ_iff p v).mpr (fun a => h _)

private structure Coding (O : Order) where
  code : O.carrier → Nat
  inj : ∀ {a b}, code a = code b → a = b

private noncomputable def tuple {O : Order} (C : Coding O) (n k : Nat) : Fin n → O.carrier := by
  classical
  let code := fun (v : Fin n → O.carrier) => StrictPresentation.tupleCode (fun i => C.code (v i))
  exact if h : ∃ v, code v = k then Classical.choose h else fun _ => O.bot

private theorem tuples_onto {O : Order} (C : Coding O) {n : Nat} (v : Fin n → O.carrier) :
    ∃ k, tuple C n k = v := by
  classical
  let code := fun (w : Fin n → O.carrier) => StrictPresentation.tupleCode (fun i => C.code (w i))
  have h : ∃ w, code w = code v := ⟨v,rfl⟩
  refine ⟨code v,?_⟩
  change (if h : ∃ w, code w = code v then Classical.choose h else _) = _
  rw [dite_eq_left h]
  have eq := StrictPresentation.tupleCode_inj (Classical.choose_spec h)
  exact funext (fun i => C.inj (congrFun eq i))

private noncomputable def entry {O : Order} (C : Coding O) (k : Nat) := tuple C 1 k 0

private theorem entries_onto {O : Order} (C : Coding O) (a : O.carrier) :
    ∃ k, entry C k = a := by
  obtain ⟨k,h⟩ := tuples_onto C (fun _ : Fin 1 => a)
  exact ⟨k,congrFun h 0⟩

private def sameType (O : Order) {n} (a b : Fin n → O.carrier) :=
  ∀ p : OrderFormula n, holds O p a ↔ holds O p b

private noncomputable def separate (O : Order) {n} (a b : Fin n → O.carrier) : OrderFormula n := by
  classical
  exact if h : ∃ p, holds O p a ∧ ¬ holds O p b then Classical.choose h else truth

private theorem own_separator (O : Order) {n} (a b : Fin n → O.carrier) :
    holds O (separate O a b) a := by
  classical
  unfold separate
  split
  next h => exact (Classical.choose_spec h).1
  next => exact true_holds _

private noncomputable def orbit (O : Order) (C : Coding O) {n} (a : Fin n → O.carrier) :
    OrderFormula n := .conj (fun k => separate O a (tuple C n k))

private theorem own_orbit (O : Order) (C : Coding O) {n} (a : Fin n → O.carrier) :
    holds O (orbit O C a) a := fun _ => own_separator _ _ _

private theorem orbit_type (O : Order) (C : Coding O) {n} (a b : Fin n → O.carrier)
    (h : holds O (orbit O C a) b) : sameType O a b := by
  classical
  obtain ⟨k,hk⟩ := tuples_onto C b
  have hb : holds O (separate O a b) b := hk ▸ h k
  have transfer (p : OrderFormula n) (hp : holds O p a) : holds O p b := by
    apply Classical.byContradiction
    intro hn
    have hex : ∃ q, holds O q a ∧ ¬ holds O q b := ⟨p,hp,hn⟩
    simp only [separate,dite_eq_left hex] at hb
    exact (Classical.choose_spec hex).2 hb
  intro p
  exact ⟨transfer p,fun hp => Classical.byContradiction (fun hn => transfer (.neg p) hn hp)⟩

private noncomputable def signed {n} (h : Prop) (p : OrderFormula n) : OrderFormula n := by
  classical
  exact if h then p else .neg p

private theorem signed_iff {T : Order} {n} (h : Prop) (p : OrderFormula n) (b : Fin n → T.carrier) :
    holds T (signed h p) b ↔ (h ↔ holds T p b) := by
  classical
  by_cases hh : h <;> simp [signed,hh,holds]

private def finAll {n m : Nat} (p : Fin n → OrderFormula m) : OrderFormula m :=
  .conj (fun i => if h : i < n then p ⟨i,h⟩ else truth)

private theorem finAll_iff {T : Order} {n m} (p : Fin n → OrderFormula m) (v : Fin m → T.carrier) :
    holds T (finAll p) v ↔ ∀ i, holds T (p i) v := by
  change (∀ i : Nat, holds T (if h : i < n then p ⟨i,h⟩ else truth) v) ↔ _
  constructor
  · intro h i
    simpa only [dite_eq_left i.isLt] using h i.val
  · intro h i
    split
    · exact h _
    · exact true_holds _

private noncomputable def diagram (O : Order) {n} (v : Fin n → O.carrier) : OrderFormula n :=
  finAll (fun i => finAll (fun j => both (signed (v i = v j) (.eqVar i j))
    (signed (O.le (v i) (v j)) (.leVar i j))))

private theorem diagram_iff {O T : Order} {n} (v : Fin n → O.carrier) (w : Fin n → T.carrier) :
    holds T (diagram O v) w ↔ ∀ i j, (v i = v j ↔ w i = w j) ∧
      (O.le (v i) (v j) ↔ T.le (w i) (w j)) := by
  simp only [diagram,finAll_iff,both_iff,signed_iff]
  rfl

private def someForm {n} (p : Nat → OrderFormula n) : OrderFormula n :=
  .neg (.conj (fun k => .neg (p k)))

private theorem some_iff {T : Order} {n} (p : Nat → OrderFormula n) (w : Fin n → T.carrier) :
    holds T (someForm p) w ↔ ∃ k, holds T (p k) w := by
  classical
  change (¬ ∀ k, ¬ holds T (p k) w) ↔ _
  simp

private noncomputable def localFormula (O : Order) (C : Coding O) {n}
    (v : Fin n → O.carrier) : OrderFormula n :=
  let next := fun k => orbit O C (Fin.cases (entry C k) v)
  both (diagram O v) (both (.conj (fun k => .ex (next k))) (univ (someForm next)))

private theorem local_iff {O T : Order} (C : Coding O) {n}
    (v : Fin n → O.carrier) (w : Fin n → T.carrier) :
    holds T (localFormula O C v) w ↔
      (∀ i j, (v i = v j ↔ w i = w j) ∧ (O.le (v i) (v j) ↔ T.le (w i) (w j))) ∧
      (∀ a, ∃ b, holds T (orbit O C (Fin.cases a v)) (Fin.cases b w)) ∧
      (∀ b, ∃ a, holds T (orbit O C (Fin.cases a v)) (Fin.cases b w)) := by
  simp only [localFormula,both_iff,diagram_iff,univ_iff,some_iff]
  apply and_congr Iff.rfl
  apply and_congr
  · constructor
    · intro h a
      obtain ⟨k,rfl⟩ := entries_onto C a
      exact h k
    · exact fun h k => h (entry C k)
  · apply forall_congr'
    intro b
    constructor
    · exact fun ⟨k,hk⟩ => ⟨_,hk⟩
    · rintro ⟨a,ha⟩
      obtain ⟨k,rfl⟩ := entries_onto C a
      exact ⟨k,ha⟩

private noncomputable def scott (O : Order) (C : Coding O) : OrderFormula 0 :=
  both (orbit O C (n := 0) Fin.elim0)
    (.conj (fun n => .conj (fun k => close (implies (orbit O C (tuple C n k))
      (localFormula O C (tuple C n k))))))

private theorem scott_iff {O T : Order} (C : Coding O) :
    holds T (scott O C) Fin.elim0 ↔
    holds T (orbit O C (n := 0) Fin.elim0) Fin.elim0 ∧
    ∀ {n : Nat} (v : Fin n → O.carrier) (w : Fin n → T.carrier),
      holds T (orbit O C v) w → holds T (localFormula O C v) w := by
  rw [scott,both_iff]
  apply and_congr Iff.rfl
  constructor
  · intro h n v w
    obtain ⟨k,rfl⟩ := tuples_onto C v
    exact (implies_iff _ _ w).mp ((close_iff _).mp (h n k) w)
  · intro h n k
    apply (close_iff _).mpr
    exact fun w => (implies_iff _ _ w).mpr (h (tuple C n k) w)

private theorem scott_self (O : Order) (C : Coding O) : holds O (scott O C) Fin.elim0 := by
  apply (scott_iff C).mpr
  refine ⟨own_orbit O C _,?_⟩
  intro n v w horb
  apply (orbit_type O C v w horb _).mp
  apply (local_iff C v v).mpr
  exact ⟨fun _ _ => ⟨Iff.rfl,Iff.rfl⟩,fun a => ⟨a,own_orbit _ _ _⟩, fun b => ⟨b,own_orbit _ _ _⟩⟩

private theorem models_iff {O T : Order} (C : Coding O) (K : Coding T) (hO : Bounds O) (hT : Bounds T) :
    holds T (scott O C) Fin.elim0 ↔ Nonempty (Iso T O) := by
  constructor
  · intro h
    obtain ⟨he,hlocal⟩ := (scott_iff C).mp h
    let s : ScottBackForth.TupleSystem O T := {
      rel := fun a b => holds T (orbit O C a) b
      empty := he
      atomic := fun {n} {a} {b} hab => ((local_iff C a b).mp (hlocal a b hab)).1
      forth := fun {n} {a} {b} hab => ((local_iff C a b).mp (hlocal a b hab)).2.1
      back := fun {n} {a} {b} hab => ((local_iff C a b).mp (hlocal a b hab)).2.2 }
    exact ⟨(ScottBackForth.build s (entry C) (entry K) (entries_onto C) (entries_onto K) hO hT).symm⟩
  · rintro ⟨e⟩
    exact (transport_holds e (scott O C) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)).mpr (scott_self O C)

/-- Scott sentences for the actual normalized factors and all countable
    principal intervals, including finite carriers. -/
theorem scott_principle (N : NormalFactor) (L : OnePoint.FactorOps N.carrier N.le) :
    ∃ p : OrderFormula 0, ∀ (A : BACode) (x : Nat), eval p A x Fin.elim0 ↔
      Nonempty (Iso (principal A x) N.order) := by
  let C : Coding N.order := ⟨Subtype.val,fun h => Subtype.ext h⟩
  have bN : Bounds N.order :=
    ⟨fun a b h k => Subtype.ext (L.antisymm a.property b.property h k),
      fun a => L.lower a.property, fun a => L.upper a.property⟩
  refine ⟨scott N.order C,?_⟩
  intro A x
  let K : Coding (principal A x) := ⟨Subtype.val,fun h => Subtype.ext h⟩
  exact (principal_holds _ A x Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)).symm.trans
    (models_iff C K bN (principal_bounds A x))

end FaithfulBorel.ScottConstruction

/-! ## Theorem 1.1 under the rigid Ketonen and descriptive-set-theoretic inputs -/

namespace FaithfulBorel

/-- Sections 3 and 4 give a faithful reduction from countable graphs to
    countable Boolean algebras for every rigid realization of the strict
    finite-embedding monoid. -/
theorem faithfulGraphReduction (R : RealizationTable.RigidRealization) :
    IsFaithfulReduction graphSpace baSpace GraphEq BAEq
      (OnePoint.graphSum (RealizationTable.table R) (RealizationTable.laws R)) :=
  graph_reduction_of_rigid_realization R ScottConstruction.scott_principle

/-- The hypothesis named rigidKetonen is the part of the manuscript's
    Theorem 2.1 used here. Its inputs for the concrete finite-embedding
    monoid, including countability and conicality, are all proved above. -/
theorem booleanAlgebras_faithfullyBorelComplete_of_inputs
    (rigidKetonen : KetonenInterface.RigidKetonen)
    (graphs : FaithfullyBorelComplete graphSpace GraphEq)
    (separation : ProjectionSeparation) : FaithfullyBorelComplete baSpace BAEq :=
  booleanAlgebras_faithfullyBorelComplete_of_rigidKetonen
    (KetonenInterface.onStrict rigidKetonen) ScottConstruction.scott_principle graphs separation

end FaithfulBorel
end

/-! ## Source module RigidKetonen -/
section
/-! ## The countable monoid, rigid Boolean families and the Pierce construction -/

/-! ## The statement and its Boolean algebra interface -/

namespace FaithfulBorel.RigidKetonen

open KetonenInterface

abbrev Structure := Collapse.Order
abbrev Times := Collapse.product

/-- A bounded order isomorphism between Boolean algebras preserves meet, join
and complement, since all three are determined by the order. -/
def Isomorphic (A B : Structure) : Prop := Nonempty (Collapse.Iso A B)

theorem Isomorphic.refl (A : Structure) : Isomorphic A A :=
  ⟨StrictPrincipal.ident A⟩

theorem Isomorphic.symm {A B} (h : Isomorphic A B) : Isomorphic B A :=
  h.elim fun e => ⟨e.symm⟩

theorem Isomorphic.trans {A B C} (h : Isomorphic A B) (k : Isomorphic B C) :
    Isomorphic A C := h.elim fun e => k.elim fun f => ⟨e.trans f⟩

theorem Isomorphic.prod {A B C D} (h : Isomorphic A B) (k : Isomorphic C D) :
    Isomorphic (Times A C) (Times B D) := h.elim fun e => k.elim fun f => ⟨e.prod f⟩

theorem prodAssoc (A B C : Structure) :
    Isomorphic (Times (Times A B) C) (Times A (Times B C)) :=
  ⟨{ toFun := fun p => (p.1.1, p.1.2, p.2)
     invFun := fun p => ((p.1, p.2.1), p.2.2)
     left := fun _ => rfl
     right := fun _ => rfl
     le_iff := fun _ _ => and_assoc
     bot := rfl
     top := rfl }⟩

theorem prodComm (A B : Structure) : Isomorphic (Times A B) (Times B A) :=
  ⟨{ toFun := Prod.swap
     invFun := Prod.swap
     left := fun _ => rfl
     right := fun _ => rfl
     le_iff := fun _ _ => and_comm
     bot := rfl
     top := rfl }⟩

/-- Boolean algebras may be trivial. The arbitrary factor in clause (3)
has no countability hypothesis. -/
structure BooleanOps (A : Structure) where
  inf : A.carrier → A.carrier → A.carrier
  sup : A.carrier → A.carrier → A.carrier
  neg : A.carrier → A.carrier
  bounds : StrictPrincipal.Bounds A
  refl : ∀ x, A.le x x
  trans : ∀ {x y z}, A.le x y → A.le y z → A.le x z
  meet : ∀ x y z, A.le z (inf x y) ↔ A.le z x ∧ A.le z y
  join : ∀ x y z, A.le (sup x y) z ↔ A.le x z ∧ A.le y z
  meet_neg : ∀ x, inf x (neg x) = A.bot
  join_neg : ∀ x, sup x (neg x) = A.top
  distribute : ∀ x y z, inf x (sup y z) = sup (inf x y) (inf x z)

def Boolean (A : Structure) : Prop := Nonempty (BooleanOps A)

theorem boolean_of_countable {A} (C : CountableBoolean A) : Boolean A :=
  ⟨⟨C.inf, C.sup, C.neg, C.bounds, C.refl, C.trans, C.meet, C.join,
    C.meet_neg, C.join_neg, C.distribute⟩⟩

/-- Below p the top is p and the relative complement of x is p ∧ ¬x. -/
theorem boolean_below {A} (C : CountableBoolean A) (p : A.carrier) :
    Boolean (below C p) := by
  have inf_le (x y) := (C.meet x y _).mp (C.refl _)
  have inf_of_ge {x y} (h : A.le y x) : C.inf x y = y :=
    C.bounds.anti _ _ (inf_le x y).2 ((C.meet x y y).mpr ⟨h, C.refl _⟩)
  have inf_top (x) : C.inf x A.top = x :=
    C.bounds.anti _ _ (inf_le x A.top).1 ((C.meet x A.top x).mpr ⟨C.refl _, C.bounds.upper _⟩)
  let inf (x y : (below C p).carrier) : (below C p).carrier :=
    ⟨C.inf x.val y.val, C.trans (inf_le _ _).1 x.property⟩
  let sup (x y : (below C p).carrier) : (below C p).carrier :=
    ⟨C.sup x.val y.val, (C.join _ _ p).mpr ⟨x.property, y.property⟩⟩
  let neg (x : (below C p).carrier) : (below C p).carrier :=
    ⟨C.inf p (C.neg x.val), (inf_le _ _).1⟩
  refine ⟨{ inf := inf, sup := sup, neg := neg
            bounds := ⟨fun _ _ h k => Subtype.ext (C.bounds.anti _ _ h k),
              fun _ => C.bounds.lower _, fun x => x.property⟩
            refl := fun _ => C.refl _
            trans := fun h k => C.trans h k
            meet := fun _ _ _ => C.meet _ _ _
            join := fun _ _ _ => C.join _ _ _
            meet_neg := ?_, join_neg := ?_
            distribute := fun _ _ _ => Subtype.ext (C.distribute _ _ _) }⟩
  · intro x
    apply Subtype.ext
    change C.inf x.val (C.inf p (C.neg x.val)) = A.bot
    apply C.bounds.anti _ _ _ (C.bounds.lower _)
    rw [← C.meet_neg x.val]
    exact (C.meet _ _ _).mpr ⟨(inf_le _ _).1, C.trans (inf_le _ _).2 (inf_le _ _).2⟩
  · intro x
    apply Subtype.ext
    change C.sup x.val (C.inf p (C.neg x.val)) = p
    have h := C.distribute p x.val (C.neg x.val)
    rw [C.join_neg, inf_top, inf_of_ge x.property] at h
    exact h.symm

class MonoidLaws (M : Type) [Add M] [Zero M] : Prop where
  add_assoc : ∀ a b c : M, (a+b)+c = a+(b+c)
  add_comm : ∀ a b : M, a+b = b+a
  zero_add : ∀ a : M, 0+a = a
  add_zero : ∀ a : M, a+0 = a
  conical : ∀ a b : M, a+b=0 → a=0 ∧ b=0

def CountableIndex (M : Type) : Prop := ∃ enum : Nat → M, ∀ x, ∃ n, enum n = x

/-- The first two clauses of the manuscript. The carrier of each algebra
comes with an injection into the naturals, including when it is finite. -/
structure Family (M : Type) [Add M] [Zero M] where
  algebra : M → Structure
  boolean : ∀ a, CountableBoolean (algebra a)
  zero_trivial : (algebra 0).bot = (algebra 0).top
  product_iso : ∀ a b, Isomorphic (Times (algebra a) (algebra b)) (algebra (a+b))
  separates : ∀ {a b}, Isomorphic (algebra a) (algebra b) → a = b

variable {M : Type} [Add M] [Zero M]

/-- The two cases established in the proof of Proposition 2.12.1 (Pierce
numbering). At a nonzero remainder the same E works for every nonzero s. -/
def PositiveFactors (F : Family M) : Prop :=
  ∀ {a b}, a ≠ 0 → b ≠ 0 → ∀ D : Structure, Boolean D →
    Isomorphic (F.algebra b) (Times (F.algebra a) D) →
    ∃ t, a+t=b ∧
      (t=0 → ∀ s, s≠0 → Isomorphic (Times D (F.algebra s)) (F.algebra s)) ∧
      (t≠0 → ∃ E : Structure, Boolean E ∧ Isomorphic (Times D E) (F.algebra t) ∧
        ∀ s, s≠0 → Isomorphic (Times E (F.algebra s)) (F.algebra s))

/-- Clause (3) of the rigid Ketonen theorem, including zero indices. -/
def Factors (F : Family M) : Prop :=
  ∀ {a b}, ∀ D : Structure, Boolean D →
    Isomorphic (F.algebra b) (Times (F.algebra a) D) →
    ∃ t, a+t=b ∧
      (∀ s, s≠0 → Isomorphic (Times D (F.algebra s)) (F.algebra (t+s))) ∧
      (t≠0 → ∃ E : Structure, Boolean E ∧ Isomorphic (Times D E) (F.algebra t) ∧
        ∀ s, s≠0 → Isomorphic (Times E (F.algebra s)) (F.algebra s))

/-- The unconditional mathematical statement of thm:rigid-ketonen. -/
def Statement : Prop :=
  ∀ (M : Type) [Add M] [Zero M] [MonoidLaws M], CountableIndex M →
    ∃ F : Family M, Factors F

end FaithfulBorel.RigidKetonen

/-! ## Pure embeddings -/

namespace FaithfulBorel.RigidKetonen

/-- An injective additive map whose image contains all remainders of
equations between its elements. This is purity as defined in Section 2. -/
structure PureEmbedding (M N : Type) [Add M] [Zero M] [Add N] [Zero N] where
  toFun : M → N
  injective : ∀ {a b}, toFun a = toFun b → a = b
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_zero : toFun 0 = 0
  pure : ∀ {a b : M} {u : N}, toFun a + u = toFun b → ∃ t, toFun t = u

namespace PureEmbedding

variable {M N K : Type} [Add M] [Zero M] [Add N] [Zero N] [Add K] [Zero K]

def id (M : Type) [Add M] [Zero M] : PureEmbedding M M where
  toFun a := a
  injective h := h
  map_add _ _ := rfl
  map_zero := rfl
  pure := fun {_ _ u} _ => ⟨u, rfl⟩

theorem map_ne_zero (i : PureEmbedding M N) {a : M} (ha : a ≠ 0) : i.toFun a ≠ 0 :=
  fun h => ha (i.injective (h.trans i.map_zero.symm))

/-- Purity is transitive (Lemma `lem:pure-union`, part 1). First descend a
remainder to the intermediate image, then descend it to the original monoid. -/
def comp (j : PureEmbedding N K) (i : PureEmbedding M N) : PureEmbedding M K where
  toFun a := j.toFun (i.toFun a)
  injective h := i.injective (j.injective h)
  map_add a b := (congrArg j.toFun (i.map_add a b)).trans (j.map_add _ _)
  map_zero := (congrArg j.toFun i.map_zero).trans j.map_zero
  pure := by
    intro a b u h
    obtain ⟨v, hv⟩ := j.pure h
    have hv' : i.toFun a + v = i.toFun b := by
      apply j.injective
      rw [j.map_add, hv]
      exact h
    obtain ⟨t, ht⟩ := i.pure hv'
    exact ⟨t, (congrArg j.toFun ht).trans hv⟩

end PureEmbedding

end FaithfulBorel.RigidKetonen

/-! ## Splitting an element into two special generators -/

namespace FaithfulBorel.RigidKetonen
namespace SpecialSplit

/-! The elementary extension in Proposition 2.13.3. A normal form `(a,i)`
    records an old element and a signed number of the two new generators.
    An opposite pair of generators contributes one copy of `e`. -/

private def carry (i j : Int) : Nat := i.toNat + j.toNat - (i+j).toNat

private theorem pos_balance (i j : Int) :
    carry i j + (i+j).toNat = i.toNat + j.toNat := by
  unfold carry
  omega

private theorem neg_balance (i j : Int) :
    carry i j + (-(i+j)).toNat = (-i).toNat + (-j).toNat := by
  unfold carry
  omega

private theorem carry_assoc (i j k : Int) :
    carry i j + carry (i+j) k = carry j k + carry i (j+k) := by
  have h₁ := pos_balance i j
  have h₂ := pos_balance (i+j) k
  have h₃ := pos_balance j k
  have h₄ := pos_balance i (j+k)
  rw [Int.add_assoc] at h₂
  omega

private theorem carry_comm (i j : Int) : carry i j = carry j i := by
  simp [carry, Nat.add_comm, Int.add_comm]

@[simp] private theorem carry_zero (i : Int) : carry i 0 = 0 := by simp [carry]
@[simp] private theorem zero_carry (i : Int) : carry 0 i = 0 := by simp [carry]

variable {M : Type} [Add M] [Zero M] [MonoidLaws M]

local instance addAssoc : Std.Associative (α := M) (· + ·) := ⟨MonoidLaws.add_assoc⟩
local instance addComm : Std.Commutative (α := M) (· + ·) := ⟨MonoidLaws.add_comm⟩

/-- Repeated addition, including the empty sum. -/
def copies {A : Type} [Add A] [Zero A] (x : A) : Nat → A
  | 0 => 0
  | n+1 => copies x n + x

omit [MonoidLaws M] in
@[simp] theorem copies_zero (x : M) : copies x 0 = 0 := rfl
@[simp] theorem copies_one (x : M) : copies x 1 = x := MonoidLaws.zero_add _

theorem copies_add (x : M) (n m : Nat) :
    copies x (n+m) = copies x n + copies x m := by
  induction m with
  | zero => exact (MonoidLaws.add_zero _).symm
  | succ m ih =>
    change copies x (n+m) + x = copies x n + (copies x m + x)
    rw [ih, MonoidLaws.add_assoc]

private theorem copies_eq_zero {x : M} (hx : x ≠ 0) {n : Nat}
    (h : copies x n = 0) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k => exact False.elim (hx ((MonoidLaws.conical _ _ h).2))

/-- The signed coordinate counts the surplus of the first generator over the second. -/
structure Extension (M : Type) (e : M) where
  old : M
  offset : Int

omit [Add M] [Zero M] [MonoidLaws M] in
@[ext] theorem Extension.ext {e : M} {x y : Extension M e}
    (h : x.old = y.old) (k : x.offset = y.offset) : x = y := by
  cases x; cases y; cases h; cases k; rfl

variable (e : M)

instance : Zero (Extension M e) := ⟨⟨0,0⟩⟩
instance : Add (Extension M e) where
  add x y := ⟨x.old + y.old + copies e (carry x.offset y.offset), x.offset+y.offset⟩

omit [Add M] [MonoidLaws M] in
@[simp] theorem old_zero : (0 : Extension M e).old = 0 := rfl
omit [Add M] [MonoidLaws M] in
@[simp] theorem offset_zero : (0 : Extension M e).offset = 0 := rfl
omit [MonoidLaws M] in
@[simp] theorem offset_add (x y : Extension M e) : (x+y).offset = x.offset+y.offset := rfl
omit [MonoidLaws M] in
private theorem old_add (x y : Extension M e) :
    (x+y).old = x.old + y.old + copies e (carry x.offset y.offset) := rfl

theorem extensionLaws (he : e ≠ 0) : MonoidLaws (Extension M e) where
  add_assoc x y z := by
    apply Extension.ext
    · simp only [old_add, offset_add]
      have hc := congrArg (copies e) (carry_assoc x.offset y.offset z.offset)
      simp only [copies_add] at hc
      calc
        _ = (x.old+y.old+z.old) +
            (copies e (carry x.offset y.offset) + copies e (carry (x.offset+y.offset) z.offset)) := by ac_rfl
        _ = _ := by rw [hc]; ac_rfl
    · exact Int.add_assoc _ _ _
  add_comm x y := by
    apply Extension.ext
    · simp only [old_add, carry_comm x.offset y.offset, MonoidLaws.add_comm x.old y.old]
    · exact Int.add_comm _ _
  zero_add x := by
    apply Extension.ext <;> simp [old_add, MonoidLaws.zero_add, MonoidLaws.add_zero]
  add_zero x := by
    apply Extension.ext <;> simp [old_add, MonoidLaws.add_zero]
  conical x y h := by
    have hOld := congrArg Extension.old h
    have hOff := congrArg Extension.offset h
    simp only [old_add, old_zero] at hOld
    simp only [offset_add, offset_zero] at hOff
    obtain ⟨hxy, hcarry⟩ := MonoidLaws.conical _ _ hOld
    obtain ⟨hx,hy⟩ := MonoidLaws.conical _ _ hxy
    have hc := copies_eq_zero he hcarry
    unfold carry at hc
    rw [hOff] at hc
    constructor
    · apply Extension.ext hx; change x.offset = 0; omega
    · apply Extension.ext hy; change y.offset = 0; omega

/-- The canonical inclusion of the original monoid. -/
def embed (a : M) : Extension M e := ⟨a,0⟩
def first : Extension M e := ⟨0,1⟩
def second : Extension M e := ⟨0,-1⟩

omit [Add M] [MonoidLaws M] in
@[simp] theorem embed_zero : embed e 0 = 0 := rfl
theorem embed_add (a b : M) : embed e (a+b) = embed e a + embed e b := by
  apply Extension.ext
  · change a+b = a+b+0
    exact (MonoidLaws.add_zero _).symm
  · rfl

omit [Add M] [Zero M] [MonoidLaws M] in
theorem embed_injective {a b : M} (h : embed e a = embed e b) : a = b :=
  congrArg Extension.old h

theorem split_element : embed e e = first e + second e := by
  apply Extension.ext
  · change e = 0 + 0 + copies e 1
    simp [MonoidLaws.zero_add]
  · rfl

/-- A special element absorbs only the neutral element. -/
def IsSpecial {A : Type} [Add A] [Zero A] (x : A) : Prop :=
  ∀ y, x+y=x → y=0

omit [MonoidLaws M] in
/-- Summands between two old elements stay inside the original monoid. -/
theorem pure {a b : M} {x : Extension M e} (h : embed e a + x = embed e b) :
    ∃ c, x = embed e c := by
  have hz := congrArg Extension.offset h
  change 0 + x.offset = 0 at hz
  exact ⟨x.old, Extension.ext rfl (by change x.offset = 0; omega)⟩

private theorem special_of_old {x : Extension M e} (hs : IsSpecial x.old) :
    IsSpecial x := by
  intro y h
  have hz := congrArg Extension.offset h
  change x.offset + y.offset = x.offset at hz
  have hy : y.offset = 0 := by omega
  have hOld := congrArg Extension.old h
  simp only [old_add, hy, carry_zero, copies_zero, MonoidLaws.add_zero] at hOld
  exact Extension.ext (hs _ hOld) hy

theorem embed_special {a : M} (h : IsSpecial a) : IsSpecial (embed e a) :=
  special_of_old e h

private theorem zero_special : IsSpecial (0 : M) := by
  intro a h
  simpa only [MonoidLaws.zero_add] using h

theorem first_special : IsSpecial (first e) := special_of_old e zero_special
theorem second_special : IsSpecial (second e) := special_of_old e zero_special
omit [Add M] [MonoidLaws M] in
theorem first_ne_zero : first e ≠ 0 := fun h => by
  have hz := congrArg Extension.offset h
  change (1 : Int) = 0 at hz
  contradiction
omit [Add M] [MonoidLaws M] in
theorem second_ne_zero : second e ≠ 0 := fun h => by
  have hz := congrArg Extension.offset h
  change (-1 : Int) = 0 at hz
  contradiction

theorem copies_first (n : Nat) : copies (first e) n = ⟨0, n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change copies (first e) n + first e = _
    rw [ih]
    apply Extension.ext
    · change 0 + 0 + copies e (carry (n : Int) 1) = 0
      have hz : carry (n : Int) 1 = 0 := by unfold carry; omega
      simp [hz, MonoidLaws.zero_add]
    · rfl

theorem copies_second (n : Nat) : copies (second e) n = ⟨0, -(n : Int)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change copies (second e) n + second e = _
    rw [ih]
    apply Extension.ext
    · change 0 + 0 + copies e (carry (-(n : Int)) (-1)) = 0
      have hz : carry (-(n : Int)) (-1) = 0 := by unfold carry; omega
      simp [hz, MonoidLaws.zero_add]
    · change -(n : Int) + -1 = -((n+1 : Nat) : Int)
      omega

/-- Each normal form is generated by the original monoid and the two new elements. -/
theorem generated (x : Extension M e) :
    x = embed e x.old + copies (first e) x.offset.toNat +
      copies (second e) (-x.offset).toNat := by
  rw [copies_first, copies_second]
  apply Extension.ext
  · simp only [old_add, offset_add]
    change x.old = (x.old + 0 + copies e (carry 0 (x.offset.toNat : Int))) +
      0 + copies e (carry (0 + (x.offset.toNat : Int)) (-((-x.offset).toNat : Int)))
    have hz : carry (0 + (x.offset.toNat : Int)) (-((-x.offset).toNat : Int)) = 0 := by
      unfold carry
      omega
    simp only [hz, zero_carry, copies_zero, MonoidLaws.add_zero]
  · change x.offset = 0 + (x.offset.toNat : Int) + -((-x.offset).toNat : Int)
    omega

/-- An old-to-old equation must use the two generators equally often. -/
theorem balanced {a b : M} {m n : Nat}
    (h : embed e b = embed e a + copies (first e) m + copies (second e) n) :
    m = n ∧ b = a + copies e m := by
  rw [copies_first, copies_second] at h
  have hOff := congrArg Extension.offset h
  change (0 : Int) = 0 + m + -(n : Int) at hOff
  have heq : m = n := by omega
  subst n
  have hOld := congrArg Extension.old h
  change b = (a+0+copies e (carry 0 m))+0+copies e (carry (0+m) (-(m : Int))) at hOld
  have hz : carry (0+(m:Int)) (-(m:Int)) = m := by unfold carry; omega
  exact ⟨rfl, by simpa only [zero_carry, copies_zero, MonoidLaws.add_zero, hz] using hOld⟩

/-- A homomorphism of measure monoids preserves and reflects zero. -/
structure Morphism (A B : Type) [Add A] [Zero A] [Add B] [Zero B] where
  map : A → B
  zero : map 0 = 0
  add : ∀ a b, map (a+b) = map a + map b
  reflectZero : ∀ a, map a = 0 → a = 0

variable {N : Type} [Add N] [Zero N] [MonoidLaws N]

omit [MonoidLaws M] [MonoidLaws N] in
private theorem map_copies (f : Morphism M N) (x : M) (n : Nat) :
    f.map (copies x n) = copies (f.map x) n := by
  induction n with
  | zero => exact f.zero
  | succ n ih => exact (f.add _ _).trans (congrArg (· + f.map x) ih)

private theorem copies_sum (u v : N) (n : Nat) :
    copies (u+v) n = copies u n + copies v n := by
  induction n with
  | zero => exact (MonoidLaws.add_zero _).symm
  | succ n ih =>
    change copies (u+v) n + (u+v) = (copies u n+u) + (copies v n+v)
    rw [ih]
    ac_rfl

private def eval (f : Morphism M N) (u v : N) (x : Extension M e) : N :=
  f.map x.old + copies u x.offset.toNat + copies v (-x.offset).toNat

/-- Extend a map after prescribing a nonzero two-part decomposition of the image of e. -/
def lift (f : Morphism M N) (u v : N) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : f.map e = u+v) : Morphism (Extension M e) N where
  map := eval e f u v
  zero := by
    change f.map 0 + 0 + 0 = 0
    rw [f.zero, MonoidLaws.zero_add, MonoidLaws.zero_add]
  add x y := by
    let i := x.offset
    let j := y.offset
    let c := carry i j
    have hp : copies u c + copies u (i+j).toNat = copies u i.toNat + copies u j.toNat := by
      rw [← copies_add, ← copies_add, pos_balance]
    have hn : copies v c + copies v (-(i+j)).toNat =
        copies v (-i).toNat + copies v (-j).toNat := by
      rw [← copies_add, ← copies_add, neg_balance]
    change f.map (x.old + y.old + copies e c) + copies u (i+j).toNat +
        copies v (-(i+j)).toNat = _
    rw [f.add, f.add, map_copies, h, copies_sum]
    calc
      _ = (f.map x.old + f.map y.old) +
          (copies u c + copies u (i+j).toNat) +
          (copies v c + copies v (-(i+j)).toNat) := by ac_rfl
      _ = _ := by rw [hp, hn]; unfold eval; dsimp only [i,j]; ac_rfl
  reflectZero x hx := by
    obtain ⟨h₁,hv'⟩ := MonoidLaws.conical _ _ hx
    obtain ⟨hf,hu'⟩ := MonoidLaws.conical _ _ h₁
    apply Extension.ext (f.reflectZero _ hf)
    have hp := copies_eq_zero hu hu'
    have hn := copies_eq_zero hv hv'
    change x.offset = 0
    omega

omit [MonoidLaws M] in
theorem lift_embed (f : Morphism M N) (u v : N) (hu hv) (h) (a : M) :
    (lift e f u v hu hv h).map (embed e a) = f.map a := by
  change f.map a + 0 + 0 = _
  rw [MonoidLaws.add_zero, MonoidLaws.add_zero]

omit [MonoidLaws M] in
theorem lift_first (f : Morphism M N) (u v : N) (hu hv) (h) :
    (lift e f u v hu hv h).map (first e) = u := by
  change f.map 0 + copies u 1 + 0 = u
  rw [f.zero, copies_one, MonoidLaws.zero_add, MonoidLaws.add_zero]

omit [MonoidLaws M] in
theorem lift_second (f : Morphism M N) (u v : N) (hu hv) (h) :
    (lift e f u v hu hv h).map (second e) = v := by
  change f.map 0 + 0 + copies v 1 = v
  rw [f.zero, copies_one, MonoidLaws.zero_add, MonoidLaws.zero_add]

def pairCode : Nat → Nat → Nat
  | 0, b => 2*b
  | a+1, b => 2*pairCode a b+1

theorem pairCode_injective {a b c d : Nat}
    (h : pairCode a b = pairCode c d) : a = c ∧ b = d := by
  induction a generalizing c with
  | zero => cases c <;> simp only [pairCode] at h <;> omega
  | succ a ih =>
    cases c with
    | zero => simp only [pairCode] at h; omega
    | succ c =>
      have h' : pairCode a b = pairCode c d := by simp only [pairCode] at h; omega
      obtain ⟨rfl,rfl⟩ := ih h'
      exact ⟨rfl,rfl⟩

private def intCode : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

private theorem intCode_injective {i j : Int} (h : intCode i = intCode j) : i = j := by
  cases i <;> cases j <;> simp only [intCode] at h <;> first | congr 1 <;> omega | omega

omit [MonoidLaws M] [Add M] in
/-- A single splitting step preserves the countability of the ambient monoid. -/
theorem countable (hM : CountableIndex M) : CountableIndex (Extension M e) := by
  classical
  obtain ⟨enum, surj⟩ := hM
  let code (x : Extension M e) := pairCode (surj x.old).choose (intCode x.offset)
  have inj {x y} (h : code x = code y) : x = y := by
    obtain ⟨hp,hq⟩ := pairCode_injective h
    exact Extension.ext ((surj _).choose_spec.symm.trans ((congrArg enum hp).trans
      (surj _).choose_spec)) (intCode_injective hq)
  let decode (n : Nat) : Extension M e :=
    if h : ∃ x, code x = n then h.choose else 0
  refine ⟨decode, fun x => ⟨code x, ?_⟩⟩
  have h : ∃ y, code y = code x := ⟨x,rfl⟩
  simpa only [decode, dite_eq_left h] using inj h.choose_spec

end SpecialSplit
end FaithfulBorel.RigidKetonen

/-! ## Purity for a matrix refinement extension -/

namespace FaithfulBorel.RigidKetonen
namespace MatrixRefinement

/-- Four entries in row-major order. -/
structure Matrix (A : Type) where
  a : A
  b : A
  c : A
  d : A

/-- Equivalently, the alternating integer sum a + d − b − c vanishes. -/
def Balanced (r : Matrix Nat) : Prop := r.a + r.d = r.b + r.c

def rowsCols (m₀ m₁ n₀ n₁ : Nat) : Matrix Nat :=
  ⟨m₀ + n₀, m₀ + n₁, m₁ + n₀, m₁ + n₁⟩

theorem balanced_rowsCols (m₀ m₁ n₀ n₁ : Nat) : Balanced (rowsCols m₀ m₁ n₀ n₁) := by
  simp only [Balanced, rowsCols]
  omega

/-- The balanced case of Lemma 2.14.1. Subtract the smaller entry in each
row. The balance equation puts the remainder in the same column in both rows. -/
theorem balanced_decomposition (r : Matrix Nat) (hr : Balanced r) :
    ∃ m₀ m₁ n₀ n₁, (n₀ = 0 ∨ n₁ = 0) ∧ r = rowsCols m₀ m₁ n₀ n₁ := by
  obtain ⟨a, b, c, d⟩ := r
  change a + d = b + c at hr
  by_cases h : a ≤ b
  · have diff : a + (b - a) = b := by clear hr; omega
    refine ⟨a, c, 0, b - a, Or.inl rfl, ?_⟩
    simp only [rowsCols, Nat.add_zero, Matrix.mk.injEq, diff, true_and]
    omega
  · have diff : b + (a - b) = a := by clear hr; omega
    refine ⟨b, d, a - b, 0, Or.inr rfl, ?_⟩
    simp only [rowsCols, Nat.add_zero, Matrix.mk.injEq, diff, true_and, and_true]
    omega

theorem reduced_unique {m₀ m₁ n₀ n₁ m₀' m₁' n₀' n₁' : Nat}
    (h : rowsCols m₀ m₁ n₀ n₁ = rowsCols m₀' m₁' n₀' n₁')
    (h₀ : n₀ = 0 ∨ n₁ = 0) (h₁ : n₀' = 0 ∨ n₁' = 0) :
    m₀ = m₀' ∧ m₁ = m₁' ∧ n₀ = n₀' ∧ n₁ = n₁' := by
  simp only [rowsCols, Matrix.mk.injEq] at h
  omega

open SpecialSplit (copies copies_add)

def weighted {A : Type} [Add A] [Zero A] (g : Matrix A) (r : Matrix Nat) : A :=
  copies g.a r.a + copies g.b r.b + copies g.c r.c + copies g.d r.d

private local instance {A : Type} [Add A] [Zero A] [MonoidLaws A] :
    Std.Associative (α := A) (· + ·) := ⟨MonoidLaws.add_assoc⟩
private local instance {A : Type} [Add A] [Zero A] [MonoidLaws A] :
    Std.Commutative (α := A) (· + ·) := ⟨MonoidLaws.add_comm⟩

private theorem copies_sum {A : Type} [Add A] [Zero A] [MonoidLaws A]
    (x y : A) (n : Nat) : copies (x + y) n = copies x n + copies y n := by
  induction n with
  | zero => exact (MonoidLaws.add_zero _).symm
  | succ n ih => simp only [copies, ih]; ac_rfl

private theorem map_copies {M N : Type} [Add M] [Zero M] [Add N] [Zero N]
    (f : M → N) (hadd : ∀ a b, f (a + b) = f a + f b) (hz : f 0 = 0)
    (x : M) (n : Nat) : f (copies x n) = copies (f x) n := by
  induction n with
  | zero => exact hz
  | succ n ih => simp [copies, hadd, ih]

/-- The data used from the matrix extension in Proposition 2.14.2.
`cells` has the old row and column margins. Generation is (2).
Only the alternating-sum consequence of (3) is required for purity.
In the manuscript's quotient it follows from invariance of φ under a
single elementary relation and hence along a finite chain. -/
structure Data (M N : Type) [Add M] [Zero M] [Add N] [Zero N] where
  includeOld : M → N
  injective : ∀ {a b}, includeOld a = includeOld b → a = b
  map_zero : includeOld 0 = 0
  map_add : ∀ a b, includeOld (a + b) = includeOld a + includeOld b
  cells : Matrix N
  row₀ : M
  row₁ : M
  col₀ : M
  col₁ : M
  first_row : includeOld row₀ = cells.a + cells.b
  second_row : includeOld row₁ = cells.c + cells.d
  first_col : includeOld col₀ = cells.a + cells.c
  second_col : includeOld col₁ = cells.b + cells.d
  generated : ∀ h : N, ∃ x : M, ∃ r : Matrix Nat, h = includeOld x + weighted cells r
  balanced_between_old : ∀ (x y : M) (r : Matrix Nat),
    includeOld x + weighted cells r = includeOld y → Balanced r

variable {M N : Type} [Add M] [Zero M] [Add N] [Zero N] [MonoidLaws N]

/-- Every balanced linear combination of new cells is already in the old
monoid, as the indicated combination of its two rows and two columns. -/
theorem Data.weighted_in_image (P : Data M N) {r : Matrix Nat} (hr : Balanced r) :
    ∃ s : M, P.includeOld s = weighted P.cells r := by
  obtain ⟨m₀, m₁, n₀, n₁, _, rfl⟩ := balanced_decomposition r hr
  refine ⟨copies P.row₀ m₀ + copies P.row₁ m₁ + copies P.col₀ n₀ + copies P.col₁ n₁, ?_⟩
  simp only [P.map_add, map_copies P.includeOld P.map_add P.map_zero,
    P.first_row, P.second_row, P.first_col, P.second_col, copies_sum,
    weighted, rowsCols, copies_add]
  ac_rfl

/-- The pure-map part of Proposition 2.14.2, for use as the matrix step
of a chain of refinements. -/
def Data.toPureEmbedding (P : Data M N) : PureEmbedding M N where
  toFun := P.includeOld
  injective := P.injective
  map_add := P.map_add
  map_zero := P.map_zero
  pure := by
    intro a b h hab
    obtain ⟨x, r, hx⟩ := P.generated h
    have old : P.includeOld (a + x) + weighted P.cells r = P.includeOld b := by
      rw [P.map_add, MonoidLaws.add_assoc, ← hx]
      exact hab
    obtain ⟨s, hs⟩ := P.weighted_in_image (P.balanced_between_old (a+x) b r old)
    exact ⟨x+s, by rw [P.map_add, hs, ← hx]⟩

end MatrixRefinement
end FaithfulBorel.RigidKetonen

/-! ## Chains of countable monoids -/

namespace FaithfulBorel.RigidKetonen

structure CountableMonoid where
  Carrier : Type
  [add : Add Carrier]
  [zero : Zero Carrier]
  [laws : MonoidLaws Carrier]
  countable : CountableIndex Carrier

attribute [instance] CountableMonoid.add CountableMonoid.zero CountableMonoid.laws

structure Tower where
  stage : Nat → CountableMonoid
  step : ∀ n, PureEmbedding (stage n).Carrier (stage (n+1)).Carrier

/-- An increasing union up to the explicitly given pure embeddings. -/
structure Tower.Limit (T : Tower) where
  space : CountableMonoid
  incl : ∀ n, PureEmbedding (T.stage n).Carrier space.Carrier
  commute : ∀ n x, (incl (n+1)).toFun ((T.step n).toFun x) = (incl n).toFun x
  exhaustive : ∀ x : space.Carrier, ∃ n y, (incl n).toFun y = x

end FaithfulBorel.RigidKetonen

/-! ## The countable union of a chain of pure extensions -/

namespace FaithfulBorel.RigidKetonen.Tower

variable (T : Tower)

/-- The embedding obtained by traversing a finite stretch of the chain. -/
private def forward (n : Nat) : ∀ k, n ≤ k →
    PureEmbedding (T.stage n).Carrier (T.stage k).Carrier
  | 0, h => by have : n = 0 := by omega
               subst n; exact PureEmbedding.id _
  | k+1, h => if hk : n ≤ k then (T.step k).comp (forward n k hk)
              else by have : n = k+1 := by omega
                      subst n; exact PureEmbedding.id _

private theorem forward_self (n) (x : (T.stage n).Carrier) :
    (forward T n n (Nat.le_refl _)).toFun x = x := by
  cases n with
  | zero => rfl
  | succ n => simp [forward, show ¬ n+1 ≤ n by omega, PureEmbedding.id]

private theorem forward_succ {n k} (hn : n ≤ k) (x : (T.stage n).Carrier) :
    (forward T n (k+1) (by omega)).toFun x =
      (T.step k).toFun ((forward T n k hn).toFun x) := by
  simp [forward, hn, PureEmbedding.comp]

/-- A representative is a sequence that follows the inclusions from some
stage onward. Earlier coordinates play no role in its equivalence class. -/
private structure Tail where
  value : ∀ k, (T.stage k).Carrier
  coherent : ∃ n, ∀ k ≥ n, (T.step k).toFun (value k) = value (k+1)

private def tails : Setoid (Tail T) where
  r x y := ∃ n, ∀ k ≥ n, x.value k = y.value k
  iseqv := ⟨fun _ => ⟨0, fun _ _ => rfl⟩,
    fun ⟨n, h⟩ => ⟨n, fun k hk => (h k hk).symm⟩,
    fun ⟨n, h⟩ ⟨m, h'⟩ => ⟨max n m, fun k hk => (h k (by omega)).trans (h' k (by omega))⟩⟩

private abbrev Union := Quotient (tails T)
private abbrev rep := Quotient.mk (tails T)

private def start (n) (x : (T.stage n).Carrier) : Tail T where
  value k := if h : n ≤ k then (forward T n k h).toFun x else 0
  coherent := ⟨n, fun k hk => by
    simp only [dite_eq_left hk, dite_eq_left (show n ≤ k+1 by omega), forward_succ T hk]⟩

private theorem start_value {n k} (x : (T.stage n).Carrier) (h : n ≤ k) :
    (start T n x).value k = (forward T n k h).toFun x := by simp [start, h]

private theorem start_step {n k} (x : (T.stage n).Carrier) (h : n ≤ k) :
    (T.step k).toFun ((start T n x).value k) = (start T n x).value (k+1) := by
  rw [start_value T _ h, start_value T _ (show n ≤ k+1 by omega), forward_succ T h]

private def zeroTail : Tail T :=
  ⟨fun _ => 0, 0, fun k _ => (T.step k).map_zero⟩

private def addTail (x y : Tail T) : Tail T :=
  ⟨fun k => x.value k + y.value k, by
    obtain ⟨n, h⟩ := x.coherent
    obtain ⟨m, h'⟩ := y.coherent
    exact ⟨max n m, fun k hk => by rw [(T.step k).map_add, h k (by omega), h' k (by omega)]⟩⟩

private instance : Zero (Union T) := ⟨rep T (zeroTail T)⟩
private instance : Add (Union T) where
  add x y := Quotient.liftOn₂ x y (fun a b => rep T (addTail T a b)) (by
    rintro a b c d ⟨n, h⟩ ⟨m, h'⟩
    apply Quotient.sound
    refine ⟨max n m, fun k hk => ?_⟩
    change a.value k + b.value k = c.value k + d.value k
    rw [h k (by omega), h' k (by omega)])

private instance : MonoidLaws (Union T) where
  add_assoc x y z := by
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    induction z using Quotient.inductionOn with | _ c =>
    exact Quotient.sound ⟨0, fun k _ => MonoidLaws.add_assoc (a.value k) (b.value k) (c.value k)⟩
  add_comm x y := by
    induction x, y using Quotient.inductionOn₂ with | _ a b =>
    exact Quotient.sound ⟨0, fun k _ => MonoidLaws.add_comm (a.value k) (b.value k)⟩
  zero_add x := by
    induction x using Quotient.inductionOn with | _ a =>
    exact Quotient.sound ⟨0, fun k _ => MonoidLaws.zero_add (a.value k)⟩
  add_zero x := by
    induction x using Quotient.inductionOn with | _ a =>
    exact Quotient.sound ⟨0, fun k _ => MonoidLaws.add_zero (a.value k)⟩
  conical x y := by
    induction x, y using Quotient.inductionOn₂ with | _ a b =>
    intro eqZero
    obtain ⟨n, h⟩ := Quotient.exact (show rep T (addTail T a b) = rep T (zeroTail T) from eqZero)
    have both k (hk : k ≥ n) := MonoidLaws.conical (a.value k) (b.value k) (h k hk)
    exact ⟨Quotient.sound ⟨n, fun k hk => (both k hk).1⟩,
      Quotient.sound ⟨n, fun k hk => (both k hk).2⟩⟩

private theorem agree_after {x y : Tail T} {n : Nat} (hn : x.value n = y.value n)
    (hx : ∀ k ≥ n, (T.step k).toFun (x.value k) = x.value (k+1))
    (hy : ∀ k ≥ n, (T.step k).toFun (y.value k) = y.value (k+1)) :
    rep T x = rep T y := by
  apply Quotient.sound
  refine ⟨n, fun k hk => ?_⟩
  induction k with
  | zero => have eqn : n = 0 := by omega
            subst n; exact hn
  | succ k ih =>
    by_cases h : n ≤ k
    · rw [← hx _ h, ← hy _ h, ih h]
    · have eqn : n = k+1 := by omega
      subst n; exact hn

private def inclusion (n : Nat) : PureEmbedding (T.stage n).Carrier (Union T) where
  toFun x := rep T (start T n x)
  injective := by
    intro a b h
    obtain ⟨m, hm⟩ := Quotient.exact h
    let k := max m n
    have hk : n ≤ k := Nat.le_max_right _ _
    have he := hm k (Nat.le_max_left _ _)
    rw [start_value T a hk, start_value T b hk] at he
    exact (forward T n k hk).injective he
  map_add a b := by
    apply Quotient.sound
    exact ⟨n, fun k hk => by
      change (start T n (a+b)).value k = (start T n a).value k + (start T n b).value k
      simpa only [start_value T _ hk] using (forward T n k hk).map_add a b⟩
  map_zero := by
    apply Quotient.sound
    exact ⟨n, fun k hk => (start_value T 0 hk).trans (forward T n k hk).map_zero⟩
  pure := by
    intro a b u
    induction u using Quotient.inductionOn with | _ x =>
    intro h
    obtain ⟨m, hm⟩ := Quotient.exact (show
      rep T (addTail T (start T n a) x) = rep T (start T n b) from h)
    obtain ⟨l, hl⟩ := x.coherent
    let k := max (max n m) l
    have hn : n ≤ k := by dsimp [k]; omega
    have eqk := hm k (show m ≤ k by dsimp [k]; omega)
    change (start T n a).value k + x.value k = (start T n b).value k at eqk
    rw [start_value T a hn, start_value T b hn] at eqk
    obtain ⟨t, ht⟩ := (forward T n k hn).pure eqk
    refine ⟨t, agree_after T ((start_value T t hn).trans ht) ?_ ?_⟩
    · intro j hj; exact start_step T t (by omega)
    · intro j hj; exact hl j (by dsimp [k] at hj; omega)

private theorem commute' (n) (x : (T.stage n).Carrier) :
    (inclusion T (n+1)).toFun ((T.step n).toFun x) = (inclusion T n).toFun x := by
  apply agree_after T (n := n+1)
  · rw [start_value T _ (Nat.le_refl _), forward_self,
      start_value T _ (show n ≤ n+1 by omega), forward_succ T (Nat.le_refl n), forward_self]
  · intro k hk; exact start_step T _ hk
  · intro k hk; exact start_step T _ (by omega)

private theorem exhaustive' (x : Union T) :
    ∃ n y, (inclusion T n).toFun y = x := by
  induction x using Quotient.inductionOn with | _ a =>
  obtain ⟨n, hn⟩ := a.coherent
  exact ⟨n, a.value n, agree_after T ((start_value T _ (Nat.le_refl n)).trans
    (forward_self T n _)) (fun _ hk => start_step T _ hk) hn⟩

private theorem countable' : CountableIndex (Union T) := by
  classical
  let enum (n) := (T.stage n).countable.choose
  let element (p : Nat × Nat) := (inclusion T p.1).toFun (enum p.1 p.2)
  let decode (k : Nat) : Nat × Nat :=
    if h : ∃ p : Nat × Nat, SpecialSplit.pairCode p.1 p.2 = k then h.choose else (0,0)
  have decode_pair (n m) : decode (SpecialSplit.pairCode n m) = (n,m) := by
    have h : ∃ p : Nat × Nat, SpecialSplit.pairCode p.1 p.2 = SpecialSplit.pairCode n m :=
      ⟨(n,m), rfl⟩
    simp only [decode, dite_eq_left h]
    obtain ⟨he, hf⟩ := SpecialSplit.pairCode_injective h.choose_spec
    exact Prod.ext he hf
  refine ⟨fun k => element (decode k), fun x => ?_⟩
  obtain ⟨n, y, rfl⟩ := exhaustive' T x
  obtain ⟨m, hm⟩ := (T.stage n).countable.choose_spec y
  refine ⟨SpecialSplit.pairCode n m, ?_⟩
  change element (decode (SpecialSplit.pairCode n m)) = _
  rw [decode_pair]
  exact congrArg (inclusion T n).toFun hm

/-- The countable union of a chain of pure extensions is conical and every
stage embeds purely (the purity part is Lemma pure-union of the manuscript). -/
noncomputable def directLimit : T.Limit where
  space := { Carrier := Union T, countable := countable' T }
  incl := inclusion T
  commute := commute' T
  exhaustive := exhaustive' T

end FaithfulBorel.RigidKetonen.Tower

/-! ## A countable pure extension generated by special elements -/

namespace FaithfulBorel.RigidKetonen

open SpecialSplit

/-- The additive submonoid generated by special elements. Zero is itself special. -/
inductive SpecialSum {A : Type} [Add A] [Zero A] : A → Prop
  | ofSpecial {a} (h : IsSpecial a) : SpecialSum a
  | add {a b} : SpecialSum a → SpecialSum b → SpecialSum (a+b)

def SpecialGenerated (A : Type) [Add A] [Zero A] : Prop := ∀ a : A, SpecialSum a

namespace SpecialSum

variable {A B : Type} [Add A] [Zero A] [Add B] [Zero B]

theorem zero [MonoidLaws A] : SpecialSum (0 : A) :=
  .ofSpecial (by intro a h; simpa only [MonoidLaws.zero_add] using h)

theorem copies [MonoidLaws A] {x : A} (h : SpecialSum x) (n : Nat) :
    SpecialSum (SpecialSplit.copies x n) := by
  induction n with
  | zero => exact zero
  | succ n ih => exact ih.add h

theorem preserve_special (f : PureEmbedding A B) {x : A} (h : IsSpecial x) :
    IsSpecial (f.toFun x) := by
  intro y hy
  obtain ⟨a, rfl⟩ := f.pure hy
  have ha := h a (f.injective ((f.map_add _ _).trans hy))
  exact ha ▸ f.map_zero

theorem map (f : PureEmbedding A B) {x : A} (h : SpecialSum x) : SpecialSum (f.toFun x) := by
  induction h with
  | ofSpecial h => exact .ofSpecial (preserve_special f h)
  | add _ _ ih jh => rw [f.map_add]; exact ih.add jh

end SpecialSum

namespace SpecialExtension

private def splitEmbedding {M : Type} [Add M] [Zero M] [MonoidLaws M] (e : M) :
    PureEmbedding M (Extension M e) where
  toFun := embed e
  injective := embed_injective e
  map_add := embed_add e
  map_zero := embed_zero e
  pure h := (pure e h).elim fun t ht => ⟨t,ht.symm⟩

private structure Stage (M : Type) [Add M] [Zero M] where
  space : CountableMonoid
  initial : PureEmbedding M space.Carrier

variable {M : Type} [Add M] [Zero M] [MonoidLaws M]

private def Stage.succ (S : Stage M) (m : M) (hm : m ≠ 0) : Stage M where
  space := {
    Carrier := Extension S.space.Carrier (S.initial.toFun m)
    laws := extensionLaws _ (S.initial.map_ne_zero hm)
    countable := countable _ S.space.countable }
  initial := (splitEmbedding (S.initial.toFun m)).comp S.initial

private def stages (hM : CountableIndex M) (p : Nat → M) (hp : ∀ n, p n ≠ 0) :
    Nat → Stage M
  | 0 => ⟨{ Carrier := M, countable := hM }, PureEmbedding.id M⟩
  | n+1 => (stages hM p hp n).succ (p n) (hp n)

private def splitTower (hM : CountableIndex M) (p : Nat → M) (hp : ∀ n, p n ≠ 0) : Tower where
  stage n := (stages hM p hp n).space
  step n := splitEmbedding ((stages hM p hp n).initial.toFun (p n))

private theorem originals {hM : CountableIndex M} {p : Nat → M} {hp : ∀ n, p n ≠ 0}
    (L : (splitTower hM p hp).Limit) (a : M) (n : Nat) :
    (L.incl n).toFun ((stages hM p hp n).initial.toFun a) = (L.incl 0).toFun a := by
  induction n with
  | zero => rfl
  | succ n ih => exact (L.commute n _).trans ih

private theorem original_generated {hM : CountableIndex M} {p : Nat → M} {hp : ∀ n, p n ≠ 0}
    (hit : ∀ m, m ≠ 0 → ∃ n, p n = m) (L : (splitTower hM p hp).Limit)
    (a : M) : SpecialSum ((L.incl 0).toFun a) := by
  by_cases ha : a = 0
  · subst a; change SpecialSum ((L.incl 0).toFun 0)
    rw [(L.incl 0).map_zero]; exact SpecialSum.zero
  obtain ⟨n,rfl⟩ := hit a ha
  let e := (stages hM p hp n).initial.toFun (p n)
  have hq : SpecialSum (first e + second e) :=
    (SpecialSum.ofSpecial (first_special e)).add (.ofSpecial (second_special e))
  rw [← split_element] at hq
  have gen := hq.map (L.incl (n+1))
  exact (originals L (p n) (n+1)) ▸ gen

private theorem all_generated {hM : CountableIndex M} {p : Nat → M} {hp : ∀ n, p n ≠ 0}
    (hit : ∀ m, m ≠ 0 → ∃ n, p n = m) (L : (splitTower hM p hp).Limit) :
    SpecialGenerated L.space.Carrier := by
  have stagewise (n : Nat) (x : (splitTower hM p hp).stage n |>.Carrier) :
      SpecialSum ((L.incl n).toFun x) := by
    induction n with
    | zero => exact original_generated hit L x
    | succ n ih =>
      let S := stages hM p hp n
      let e := S.initial.toFun (p n)
      let y : Extension S.space.Carrier e := x
      letI : MonoidLaws (Extension S.space.Carrier e) := extensionLaws _ (S.initial.map_ne_zero (hp n))
      have old : SpecialSum ((L.incl (n+1)).toFun (embed e y.old)) := by
        exact (L.commute n y.old).symm ▸ ih y.old
      have h₁ := ((SpecialSum.ofSpecial (first_special e)).copies y.offset.toNat).map (L.incl (n+1))
      have h₂ := ((SpecialSum.ofSpecial (second_special e)).copies (-y.offset).toNat).map (L.incl (n+1))
      change SpecialSum ((L.incl (n+1)).toFun y)
      erw [congrArg (L.incl (n+1)).toFun (generated e y),
        (L.incl (n+1)).map_add, (L.incl (n+1)).map_add]
      exact (old.add h₁).add h₂
  intro x
  obtain ⟨n,y,rfl⟩ := L.exhaustive x
  exact stagewise n y

end SpecialExtension

/-- Corollary 2.13.4, in the form used to initialize the construction:
    a countable pure extension generated by special elements. -/
theorem exists_special_extension {M : Type} [Add M] [Zero M] [MonoidLaws M]
    (hM : CountableIndex M) :
    ∃ S : CountableMonoid, Nonempty (PureEmbedding M S.Carrier) ∧ SpecialGenerated S.Carrier := by
  classical
  by_cases h : ∃ m : M, m ≠ 0
  · obtain ⟨d, hd⟩ := h
    obtain ⟨f,hf⟩ := hM
    let p (n : Nat) : M := if f n = 0 then d else f n
    have hp (n) : p n ≠ 0 := by unfold p; split <;> assumption
    have hit (m : M) (hm : m ≠ 0) : ∃ n, p n = m := by
      obtain ⟨n,hn⟩ := hf m
      exact ⟨n, by simp [p,hn,hm]⟩
    let L := (SpecialExtension.splitTower ⟨f,hf⟩ p hp).directLimit
    exact ⟨L.space, ⟨L.incl 0⟩, SpecialExtension.all_generated hit L⟩
  · refine ⟨{ Carrier := M, countable := hM }, ⟨PureEmbedding.id M⟩, ?_⟩
    intro x
    have hx : x = 0 := Classical.byContradiction (fun hx => h ⟨x,hx⟩)
    exact hx ▸ SpecialSum.zero

end FaithfulBorel.RigidKetonen

/-! ## Decomposition profiles and their traces -/

namespace FaithfulBorel.RigidKetonen.DecompositionProfiles

open SpecialSplit

variable {M L : Type} [Add M] [Zero M] [MonoidLaws M]

def total {A : Type} [Add A] [Zero A] : List A → A
  | [] => 0
  | x :: xs => x + total xs

private theorem total_append (xs ys : List M) : total (xs++ys) = total xs + total ys := by
  induction xs with
  | nil => exact (MonoidLaws.zero_add _).symm
  | cons x xs ih =>
    change x + total (xs++ys) = (x+total xs)+total ys
    rw [ih, MonoidLaws.add_assoc]

/-- The value Λ(e) consists of the nonempty words of labels of finite decompositions of e. -/
def decompositionProfile (θ : M → L) (e : M) (labels : List L) : Prop :=
  ∃ xs : List M, xs ≠ [] ∧ total xs = e ∧ xs.map θ = labels

/-- The law that a special element can be recovered from its label even when
    the element with which it is compared need not be special. -/
def SeparatesSpecial (θ : M → L) : Prop :=
  ∀ x y, IsSpecial x → θ x = θ y → x = y

theorem special_list {e : M} (h : SpecialSum e) :
    ∃ xs : List M, xs ≠ [] ∧ total xs = e ∧ ∀ x ∈ xs, IsSpecial x := by
  induction h with
  | @ofSpecial a ha =>
    exact ⟨[a], by simp, MonoidLaws.add_zero _, by simpa using ha⟩
  | add _ _ ih jh =>
    obtain ⟨xs,hx,hxsum,hxs⟩ := ih
    obtain ⟨ys,hy,hysum,hys⟩ := jh
    refine ⟨xs++ys, by simp [hx], by rw [total_append,hxsum,hysum], ?_⟩
    intro x h
    exact (List.mem_append.mp h).elim (hxs x) (hys x)

omit [MonoidLaws M] in
private theorem recover_list {θ : M → L} (sep : SeparatesSpecial θ)
    (xs ys : List M) (sp : ∀ x ∈ xs, IsSpecial x) (h : xs.map θ = ys.map θ) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj h
      rw [sep x y (sp _ (by simp)) head, ih ys (fun a ha => sp a (by simp [ha])) tail]

theorem profile_injective {θ : M → L} (gen : SpecialGenerated M) (sep : SeparatesSpecial θ)
    {e f : M} (h : decompositionProfile θ e = decompositionProfile θ f) : e=f := by
  obtain ⟨xs,hxs,htot,hsp⟩ := special_list (gen e)
  have hx : decompositionProfile θ e (xs.map θ) := ⟨xs,hxs,htot,rfl⟩
  rw [h] at hx
  obtain ⟨ys,_,hf,hl⟩ := hx
  exact htot.symm.trans ((congrArg total (recover_list sep xs ys hsp hl.symm)).trans hf)

/-- Rows have sums a,b and columns have sums c,d. -/
def BinaryRefinement (A : Type) [Add A] : Prop :=
  ∀ a b c d : A, a+b=c+d → ∃ p q r s : A, a=p+q ∧ b=r+s ∧ c=p+r ∧ d=q+s

/-- Refine one arbitrary finite decomposition against a binary decomposition. -/
theorem refine_list (refine : BinaryRefinement M) (xs : List M) (a b : M) (h : total xs = a+b) :
    ∃ rows : List (M × M), rows.map (fun p => p.1+p.2) = xs ∧
      total (rows.map Prod.fst) = a ∧ total (rows.map Prod.snd) = b := by
  induction xs generalizing a b with
  | nil =>
    obtain ⟨rfl,rfl⟩ := MonoidLaws.conical _ _ h.symm
    exact ⟨[],rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨p,q,r,s,ha,hb,hx,hxs⟩ := refine a b x (total xs) h.symm
    obtain ⟨rows,hw,hq,hs⟩ := ih q s hxs
    exact ⟨(p,r)::rows, by simp only [List.map_cons,hw,hx], by
      change p + total (rows.map Prod.fst) = a
      rw [hq,ha], by
      change r + total (rows.map Prod.snd) = b
      rw [hs,hb]⟩

/-- Pointwise sum of equally long words, extended to sets of nonempty words. -/
def profilePlus [Add L] (P Q : List L → Prop) (labels : List L) : Prop :=
  ∃ cols : List (L × L), P (cols.map Prod.fst) ∧ Q (cols.map Prod.snd) ∧
    cols.map (fun p => p.1+p.2) = labels

local instance : Std.Associative (α := M) (· + ·) := ⟨MonoidLaws.add_assoc⟩
local instance : Std.Commutative (α := M) (· + ·) := ⟨MonoidLaws.add_comm⟩

private theorem total_rows (xs : List (M × M)) :
    total (xs.map (fun p => p.1+p.2)) = total (xs.map Prod.fst)+total (xs.map Prod.snd) := by
  induction xs with
  | nil => exact (MonoidLaws.zero_add _).symm
  | cons p xs ih =>
    simp only [List.map_cons,total,ih]
    ac_rfl

omit [MonoidLaws M] [Zero M] in
private theorem match_rows [Add L] (θ : M → L) (hθ : ∀ a b, θ (a+b) = θ a + θ b)
    (cols : List (L × L)) (xs ys : List M)
    (hx : xs.map θ = cols.map Prod.fst) (hy : ys.map θ = cols.map Prod.snd) :
    ∃ rows : List (M × M), rows.map Prod.fst = xs ∧ rows.map Prod.snd = ys ∧
      rows.map (fun p => θ (p.1+p.2)) = cols.map (fun p => p.1+p.2) := by
  induction cols generalizing xs ys with
  | nil =>
    cases xs <;> cases ys <;> simp_all
  | cons c cs ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        obtain ⟨hx₁,hx₂⟩ := List.cons.inj hx
        obtain ⟨hy₁,hy₂⟩ := List.cons.inj hy
        obtain ⟨zs,ha,hb,hc⟩ := ih xs ys hx₂ hy₂
        exact ⟨(x,y)::zs, by simp only [List.map_cons,ha], by simp only [List.map_cons,hb],
          by simp only [List.map_cons,hc]; rw [hθ,hx₁,hy₁]⟩

theorem profile_add [Add L] (θ : M → L) (hθ : ∀ a b, θ (a+b)=θ a+θ b)
    (refine : BinaryRefinement M) (a b : M) :
    decompositionProfile θ (a+b) = profilePlus (decompositionProfile θ a) (decompositionProfile θ b) := by
  funext labels
  apply propext
  constructor
  · rintro ⟨xs,hx,hab,rfl⟩
    obtain ⟨rows,hrows,ha,hb⟩ := refine_list refine xs a b hab
    have hn : rows ≠ [] := by intro he; subst rows; exact hx hrows.symm
    let cols := rows.map (fun p => (θ p.1,θ p.2))
    refine ⟨cols, ⟨rows.map Prod.fst, by simp [hn], ha, ?_⟩,
      ⟨rows.map Prod.snd, by simp [hn], hb, ?_⟩, ?_⟩
    · simp [cols, List.map_map, Function.comp_def]
    · simp [cols, List.map_map, Function.comp_def]
    · rw [← hrows]
      simp [cols, List.map_map, Function.comp_def, hθ]
  · rintro ⟨cols, ⟨xs,hx,ha,hxs⟩, ⟨ys,_,hb,hys⟩, rfl⟩
    obtain ⟨rows,h₁,h₂,h₃⟩ := match_rows θ hθ cols xs ys hxs hys
    have hn : rows ≠ [] := by intro he; subst rows; exact hx h₁.symm
    exact ⟨rows.map (fun p => p.1+p.2), by simp [hn],
      by rw [total_rows, h₁, h₂, ha, hb], by simpa only [List.map_map, Function.comp_def] using h₃⟩

/-- A label map on a special-generated refinement monoid, with the
    separation and additivity provided by the limit model in the manuscript. -/
structure ProfileModel (M L : Type) [Add M] [Zero M] [Add L] where
  label : M → L
  add : ∀ a b, label (a+b) = label a + label b
  generated : SpecialGenerated M
  separates : SeparatesSpecial label
  refinement : BinaryRefinement M

namespace ProfileModel

variable [Add L] (P : ProfileModel M L)

/-- The literal image of Λ in the collection of predicates on words. -/
def Image := { s : List L → Prop // ∃ x : M, decompositionProfile P.label x = s }

def profile (x : M) : P.Image := ⟨decompositionProfile P.label x, x, rfl⟩

theorem profile_inj {x y} (h : P.profile x = P.profile y) : x = y :=
  profile_injective P.generated P.separates (congrArg Subtype.val h)

omit [MonoidLaws M] in
theorem profile_surj (s : P.Image) : ∃ x, P.profile x = s := by
  obtain ⟨x,h⟩ := s.property
  exact ⟨x,Subtype.ext h⟩

instance : Zero P.Image := ⟨P.profile 0⟩

instance : Add P.Image where
  add A B := ⟨profilePlus A.val B.val, by
    obtain ⟨a,ha⟩ := A.property
    obtain ⟨b,hb⟩ := B.property
    exact ⟨a+b, by rw [profile_add P.label P.add P.refinement, ha, hb]⟩⟩

theorem profile_map_add (a b) : P.profile (a+b) = P.profile a + P.profile b :=
  Subtype.ext (profile_add P.label P.add P.refinement a b)

omit [MonoidLaws M] in
theorem profile_map_zero : P.profile 0 = 0 := rfl

instance imageLaws : MonoidLaws P.Image where
  add_assoc A B C := by
    obtain ⟨a,rfl⟩ := P.profile_surj A
    obtain ⟨b,rfl⟩ := P.profile_surj B
    obtain ⟨c,rfl⟩ := P.profile_surj C
    simp only [← P.profile_map_add, MonoidLaws.add_assoc]
  add_comm A B := by
    obtain ⟨a,rfl⟩ := P.profile_surj A
    obtain ⟨b,rfl⟩ := P.profile_surj B
    exact (P.profile_map_add a b).symm.trans
      ((congrArg P.profile (MonoidLaws.add_comm a b)).trans (P.profile_map_add b a))
  zero_add A := by
    obtain ⟨a,rfl⟩ := P.profile_surj A
    rw [← P.profile_map_zero, ← P.profile_map_add, MonoidLaws.zero_add]
  add_zero A := by
    obtain ⟨a,rfl⟩ := P.profile_surj A
    rw [← P.profile_map_zero, ← P.profile_map_add, MonoidLaws.add_zero]
  conical A B := by
    obtain ⟨a,rfl⟩ := P.profile_surj A
    obtain ⟨b,rfl⟩ := P.profile_surj B
    intro h
    have h0 : a+b=0 := P.profile_inj ((P.profile_map_add a b).trans h)
    obtain ⟨rfl,rfl⟩ := MonoidLaws.conical _ _ h0
    exact ⟨rfl,rfl⟩

def embedding : PureEmbedding M P.Image where
  toFun := P.profile
  injective := P.profile_inj
  map_add := P.profile_map_add
  map_zero := P.profile_map_zero
  pure := fun {_ _ s} _ => P.profile_surj s

/-- Purity of an original submonoid is preserved in the monoid of profiles. -/
def embedSubmonoid {A : Type} [Add A] [Zero A] (i : PureEmbedding A M) :
    PureEmbedding A P.Image := P.embedding.comp i

omit [MonoidLaws M] in
theorem countable_image (hm : CountableIndex M) : CountableIndex P.Image := by
  obtain ⟨enum,hen⟩ := hm
  refine ⟨P.profile ∘ enum, fun s => ?_⟩
  obtain ⟨x,rfl⟩ := P.profile_surj s
  obtain ⟨n,hn⟩ := hen x
  exact ⟨n,congrArg P.profile hn⟩

/-- Read the original label from a profile, using injectivity of Λ. -/
noncomputable def trace (s : P.Image) : L := P.label (P.profile_surj s).choose

theorem trace_profile (x : M) : P.trace (P.profile x) = P.label x :=
  congrArg P.label (P.profile_inj (P.profile_surj (P.profile x)).choose_spec)

/-- The trace can also be read intrinsically as the unique one-coordinate
    word in the profile. -/
theorem singleton_iff (s : P.Image) (label : L) : s.val [label] ↔ P.trace s = label := by
  obtain ⟨a,rfl⟩ := P.profile_surj s
  rw [P.trace_profile]
  constructor
  · rintro ⟨xs,_,ha,hxs⟩
    cases xs with
    | nil => simp at hxs
    | cons x xs =>
      obtain ⟨hx,ht⟩ := List.cons.inj hxs
      have he : xs = [] := List.map_eq_nil_iff.mp ht
      subst xs
      have hx' : x = a := (MonoidLaws.add_zero x).symm.trans ha
      exact (congrArg P.label hx').symm.trans hx
  · intro h
    exact ⟨[a], by simp, MonoidLaws.add_zero _, by simp [h]⟩

theorem trace_add (s t : P.Image) : P.trace (s+t) = P.trace s + P.trace t := by
  obtain ⟨a,rfl⟩ := P.profile_surj s
  obtain ⟨b,rfl⟩ := P.profile_surj t
  rw [← P.profile_map_add, P.trace_profile, P.trace_profile, P.trace_profile, P.add]

private theorem profile_total (xs : List M) : P.profile (total xs) = total (xs.map P.profile) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (P.profile_map_add _ _).trans (congrArg (P.profile x + ·) ih)

/-- A word in a profile is realized by a decomposition into image elements.
    Each summand has the required trace. -/
theorem tuple_lifting (s : P.Image) (labels : List L) (h : s.val labels) :
    ∃ xs : List P.Image, xs ≠ [] ∧ total xs = s ∧ xs.map P.trace = labels := by
  obtain ⟨a,rfl⟩ := P.profile_surj s
  obtain ⟨ys,hn,ha,hy⟩ := h
  exact ⟨ys.map P.profile, by simp [hn], (P.profile_total ys).symm.trans (congrArg P.profile ha),
    by simpa only [List.map_map,Function.comp_def,P.trace_profile] using hy⟩

end ProfileModel

end FaithfulBorel.RigidKetonen.DecompositionProfiles

/-! ## Refinement in the limit of the model chain -/

namespace FaithfulBorel.RigidKetonen.Tower.Limit

variable {T : Tower} (L : T.Limit)

/-- Every element in the union can be represented at each sufficiently
late stage. The successor step transports its current representative. -/
theorem represented_late (x : L.space.Carrier) :
    ∃ n : Nat, ∀ k ≥ n, ∃ y, (L.incl k).toFun y = x := by
  obtain ⟨n, a, ha⟩ := L.exhaustive x
  refine ⟨n, ?_⟩
  intro k
  induction k with
  | zero =>
    intro hn
    have en : n = 0 := by omega
    subst n
    exact ⟨a, ha⟩
  | succ k ih =>
    intro hn
    by_cases hk : n ≤ k
    · obtain ⟨b, hb⟩ := ih hk
      exact ⟨(T.step k).toFun b, (L.commute k b).trans hb⟩
    · have en : n = k+1 := by omega
      subst n
      exact ⟨a, ha⟩

theorem specialGenerated (gen : ∀ n, SpecialGenerated (T.stage n).Carrier) :
    SpecialGenerated L.space.Carrier := by
  intro x
  obtain ⟨n, a, rfl⟩ := L.exhaustive x
  exact (gen n a).map (L.incl n)

/-- A matrix realizing a refinement at the next stage gives a matrix in
the union. Represent all four margins at one stage and reflect their sum
equation using injectivity of that stage's inclusion. -/
theorem binaryRefinement
    (step : ∀ n (a b c d : (T.stage n).Carrier), a+b=c+d →
      ∃ p q r s : (T.stage (n+1)).Carrier,
        (T.step n).toFun a = p+q ∧ (T.step n).toFun b = r+s ∧
        (T.step n).toFun c = p+r ∧ (T.step n).toFun d = q+s) :
    DecompositionProfiles.BinaryRefinement L.space.Carrier := by
  intro a b c d equation
  obtain ⟨na, ha⟩ := L.represented_late a
  obtain ⟨nb, hb⟩ := L.represented_late b
  obtain ⟨nc, hc⟩ := L.represented_late c
  obtain ⟨nd, hd⟩ := L.represented_late d
  let k := max (max na nb) (max nc nd)
  obtain ⟨a', ea⟩ := ha k (by dsimp [k]; omega)
  obtain ⟨b', eb⟩ := hb k (by dsimp [k]; omega)
  obtain ⟨c', ec⟩ := hc k (by dsimp [k]; omega)
  obtain ⟨d', ed⟩ := hd k (by dsimp [k]; omega)
  have eqk : a'+b' = c'+d' := by
    apply (L.incl k).injective
    simpa only [(L.incl k).map_add, ea, eb, ec, ed] using equation
  obtain ⟨p, q, r, s, row₀, row₁, col₀, col₁⟩ := step k a' b' c' d' eqk
  have margin (m : (T.stage k).Carrier) (u v : (T.stage (k+1)).Carrier)
      (h : (T.step k).toFun m = u+v) :
      (L.incl k).toFun m = (L.incl (k+1)).toFun u + (L.incl (k+1)).toFun v :=
    (L.commute k m).symm.trans
      ((congrArg (L.incl (k+1)).toFun h).trans ((L.incl (k+1)).map_add u v))
  refine ⟨(L.incl (k+1)).toFun p, (L.incl (k+1)).toFun q,
    (L.incl (k+1)).toFun r, (L.incl (k+1)).toFun s,
    ea.symm.trans (margin _ _ _ row₀), eb.symm.trans (margin _ _ _ row₁),
    ec.symm.trans (margin _ _ _ col₀), ed.symm.trans (margin _ _ _ col₁)⟩

end FaithfulBorel.RigidKetonen.Tower.Limit

/-! ## Finite corrections of double traces -/

namespace FaithfulBorel.RigidKetonen

/-- The adjoined identity of the trace monoid is distinct from the constant zero
function. Coordinates are indexed by ω + 1, and `none` denotes ω in either
an argument or a value. Only the trace operations needed below are recorded. -/
inductive DoubleTrace where
  | identity
  | values (f : Option Nat → Option Nat)

namespace DoubleTrace

def sumAt : Option Nat → Option Nat → Option Nat
  | some m, some n => some (m + n)
  | _, _ => none

def plus : DoubleTrace → DoubleTrace → DoubleTrace
  | identity, b => b
  | a, identity => a
  | values f, values g => values (fun k => sumAt (f k) (g k))

def full : DoubleTrace := values (fun _ => none)

def EventuallyFull : DoubleTrace → Prop
  | identity => False
  | values f => ∃ n : Nat, ∀ k ≥ n, f (some k) = none

def FiniteSupport : DoubleTrace → Prop
  | identity => True
  | values f => ∃ n : Nat, ∀ k ≥ n, f (some k) = some 0

theorem plus_full (u : DoubleTrace) : plus u full = full := by
  cases u with
  | identity => rfl
  | values f =>
    apply congrArg DoubleTrace.values
    funext k
    cases f k <;> rfl

/-- Fill each deficient coordinate by ω. The resulting correction has finite
support when the original trace is eventually ω. -/
theorem exists_correction {u : DoubleTrace} (hu : EventuallyFull u) :
    ∃ h, FiniteSupport h ∧ plus u h = full := by
  cases u with
  | identity => exact False.elim hu
  | values f =>
    obtain ⟨n, hn⟩ := hu
    let g : Option Nat → Option Nat := fun k =>
      match f k with
      | none => some 0
      | some _ => none
    refine ⟨values g, ⟨n, ?_⟩, ?_⟩
    · intro k hk
      simp [g, hn k hk]
    · apply congrArg DoubleTrace.values
      funext k
      cases he : f k <;> simp [g, he, sumAt]

end DoubleTrace

end FaithfulBorel.RigidKetonen

/-! ## The three admissible classes of bottom traces -/

namespace FaithfulBorel.RigidKetonen.DoubleTrace

/-- The third class in the definition of N⁰: eventually finite natural
coordinates tending to ω, with value ω at the last coordinate. -/
def FiniteTendingToOmega (f : Option Nat → Option Nat) : Prop :=
  f none = none ∧ ∀ bound : Nat, ∃ n, ∀ k ≥ n, ∃ v ≥ bound, f (some k) = some v

/-- The exact domain of the bottom traces; the extra identity belongs to
the finite-support class alongside the distinct constant-zero function. -/
def Admissible : DoubleTrace → Prop
  | identity => True
  | values f => (values f).FiniteSupport ∨
      (f none = none ∧ (values f).EventuallyFull) ∨ FiniteTendingToOmega f

theorem finite_admissible {t : DoubleTrace} (h : t.FiniteSupport) : t.Admissible := by
  cases t with
  | identity => trivial
  | values _ => exact Or.inl h

private theorem sumAt_comm (a b : Option Nat) : sumAt a b = sumAt b a := by
  cases a <;> cases b <;> simp [sumAt, Nat.add_comm]

private theorem plus_comm (a b : DoubleTrace) : plus a b = plus b a := by
  cases a <;> cases b <;> try rfl
  apply congrArg values
  funext k
  exact sumAt_comm _ _

private theorem sumAt_zero (x : Option Nat) : sumAt (some 0) x = x := by
  cases x <;> simp [sumAt]

private theorem addFinite {f g : Option Nat → Option Nat} (hf : (values f).FiniteSupport)
    (hg : (values g).Admissible) : (plus (values f) (values g)).Admissible := by
  obtain ⟨n, hn⟩ := hf
  rcases hg with ⟨m, hm⟩ | ⟨hω, m, hm⟩ | ⟨hω, hg⟩
  · exact Or.inl ⟨max n m, fun k hk => by
      change sumAt (f (some k)) (g (some k)) = some 0
      rw [hn k (by omega), sumAt_zero, hm k (by omega)]⟩
  · right; left
    exact ⟨by change sumAt (f none) (g none) = none; rw [hω]; cases f none <;> rfl,
      m, fun k hk => by
        change sumAt (f (some k)) (g (some k)) = none
        rw [hm k hk]; cases f (some k) <;> rfl⟩
  · right; right
    refine ⟨by change sumAt (f none) (g none) = none; rw [hω]; cases f none <;> rfl, ?_⟩
    intro bound
    obtain ⟨m, hm⟩ := hg bound
    refine ⟨max n m, fun k hk => ?_⟩
    obtain ⟨v, hv, he⟩ := hm k (by omega)
    exact ⟨v, hv, by change sumAt (f (some k)) (g (some k)) = some v
                     rw [hn k (by omega), sumAt_zero, he]⟩

private theorem addFull {f : Option Nat → Option Nat} (g : Option Nat → Option Nat)
    (hω : f none = none) (hf : (values f).EventuallyFull) :
    (plus (values f) (values g)).Admissible := by
  obtain ⟨n, hn⟩ := hf
  right; left
  exact ⟨by change sumAt (f none) _ = none; rw [hω]; rfl, n,
    fun k hk => by change sumAt (f (some k)) _ = none; rw [hn k hk]; rfl⟩

theorem plus_admissible {a b : DoubleTrace} (ha : a.Admissible) (hb : b.Admissible) :
    (plus a b).Admissible := by
  cases a with
  | identity => cases b <;> exact hb
  | values f =>
    cases b with
    | identity => exact ha
    | values g =>
      rcases ha with hf | ⟨hω, hf⟩ | ⟨fω, hf⟩
      · exact addFinite hf hb
      · exact addFull _ hω hf
      rcases hb with hg | ⟨hω, hg⟩ | ⟨gω, hg⟩
      · rw [plus_comm]; exact addFinite hg (Or.inr (Or.inr ⟨fω, hf⟩))
      · rw [plus_comm]; exact addFull _ hω hg
      right; right
      refine ⟨by change sumAt (f none) (g none) = none; rw [fω]; rfl, ?_⟩
      intro bound
      obtain ⟨n, hn⟩ := hf bound
      obtain ⟨m, hm⟩ := hg 0
      refine ⟨max n m, fun k hk => ?_⟩
      obtain ⟨v, hv, he⟩ := hn k (by omega)
      obtain ⟨w, _, hw⟩ := hm k (by omega)
      exact ⟨v+w, by omega, by change sumAt (f (some k)) (g (some k)) = some (v+w)
                               rw [he, hw]; rfl⟩

/-- The bottom m-monoid used in the Pierce hierarchy. -/
abbrev LevelZero := {t : DoubleTrace // Admissible t}

instance : Zero LevelZero := ⟨⟨identity, trivial⟩⟩
instance : Add LevelZero := ⟨fun a b => ⟨plus a.val b.val, plus_admissible a.property b.property⟩⟩

private theorem plus_assoc (a b c : DoubleTrace) : plus (plus a b) c = plus a (plus b c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  apply congrArg values
  funext k
  have point (x y z : Option Nat) : sumAt (sumAt x y) z = sumAt x (sumAt y z) := by
    cases x <;> cases y <;> cases z <;> simp [sumAt, Nat.add_assoc]
  exact point _ _ _

instance : MonoidLaws LevelZero where
  add_assoc a b c := Subtype.ext (plus_assoc a.val b.val c.val)
  add_comm a b := Subtype.ext (plus_comm a.val b.val)
  zero_add a := Subtype.ext (by change plus identity a.val = a.val; cases a.val <;> rfl)
  add_zero a := Subtype.ext (by change plus a.val identity = a.val; cases a.val <;> rfl)
  conical a b h := by
    have he : plus a.val b.val = identity := congrArg Subtype.val h
    have parts (x y : DoubleTrace) (hxy : plus x y = identity) : x = identity ∧ y = identity := by
      cases x <;> cases y <;> simp_all [plus]
    exact ⟨Subtype.ext (parts _ _ he).1, Subtype.ext (parts _ _ he).2⟩

end FaithfulBorel.RigidKetonen.DoubleTrace

/-! ## The two Pierce lifting squares -/

namespace FaithfulBorel.RigidKetonen
namespace DoubleTrace

/-- Only finitely many natural coordinates and the last coordinate may be
changed. The adjoined identity represents the same germ as the zero function. -/
def atNat : DoubleTrace → Nat → Option Nat
  | identity, _ => some 0
  | values f, k => f (some k)

def germSetoid : Setoid DoubleTrace where
  r a b := ∃ n : Nat, ∀ k ≥ n, a.atNat k = b.atNat k
  iseqv := {
    refl := fun _ => ⟨0, fun _ _ => rfl⟩
    symm := fun ⟨n, h⟩ => ⟨n, fun k hk => (h k hk).symm⟩
    trans := fun ⟨n, h⟩ ⟨m, g⟩ => ⟨max n m, fun k hk =>
      (h k (Nat.le_trans (Nat.le_max_left n m) hk)).trans
        (g k (Nat.le_trans (Nat.le_max_right n m) hk))⟩ }

def Germ := Quotient germSetoid
def germ (t : DoubleTrace) : Germ := Quotient.mk germSetoid t

theorem atNat_plus (x y : DoubleTrace) (k : Nat) :
    (plus x y).atNat k = sumAt (x.atNat k) (y.atNat k) := by
  cases x with
  | identity =>
    cases y with
    | identity => rfl
    | values f => change f (some k) = sumAt (some 0) (f (some k))
                  cases f (some k) <;> simp [sumAt]
  | values f =>
    cases y with
    | identity => change f (some k) = sumAt (f (some k)) (some 0)
                  cases f (some k) <;> rfl
    | values _ => rfl

instance : Zero Germ := ⟨germ identity⟩
instance : Add Germ where
  add x y := Quotient.liftOn₂ x y (fun a b => germ (plus a b)) (by
    rintro a b c d ⟨n, h⟩ ⟨m, e⟩
    apply Quotient.sound
    refine ⟨max n m, fun k hk => ?_⟩
    rw [atNat_plus, atNat_plus, h k (by omega), e k (by omega)])

theorem germ_add (x y : DoubleTrace) : germ (plus x y) = germ x + germ y := rfl

instance : MonoidLaws Germ where
  add_assoc x y z := by
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    induction z using Quotient.inductionOn with | _ c =>
    apply Quotient.sound
    refine ⟨0, fun k _ => ?_⟩
    change (plus (plus a b) c).atNat k = (plus a (plus b c)).atNat k
    simp only [atNat_plus]
    cases a.atNat k <;> cases b.atNat k <;> cases c.atNat k <;> simp [sumAt, Nat.add_assoc]
  add_comm x y := by
    induction x, y using Quotient.inductionOn₂ with | _ a b =>
    apply Quotient.sound
    refine ⟨0, fun k _ => ?_⟩
    change (plus a b).atNat k = (plus b a).atNat k
    simp only [atNat_plus]
    cases a.atNat k <;> cases b.atNat k <;> simp [sumAt, Nat.add_comm]
  zero_add x := by
    induction x using Quotient.inductionOn with | _ a =>
    change germ (plus identity a) = germ a
    cases a <;> rfl
  add_zero x := by
    induction x using Quotient.inductionOn with | _ a =>
    change germ (plus a identity) = germ a
    cases a <;> rfl
  conical x y := by
    induction x, y using Quotient.inductionOn₂ with | _ a b =>
    intro h
    obtain ⟨n, hn⟩ := Quotient.exact (show germ (plus a b) = germ identity from h)
    have point (k) (hk : k ≥ n) : a.atNat k = some 0 ∧ b.atNat k = some 0 := by
      have e := hn k hk
      rw [atNat_plus] at e
      change sumAt (a.atNat k) (b.atNat k) = some 0 at e
      cases ha : a.atNat k <;> cases hb : b.atNat k <;> simp_all [sumAt]
    exact ⟨Quotient.sound ⟨n, fun k hk => (point k hk).1⟩,
      Quotient.sound ⟨n, fun k hk => (point k hk).2⟩⟩

theorem eventuallyFull_of_germ {t : DoubleTrace} (h : germ t = germ full) :
    EventuallyFull t := by
  obtain ⟨n, hn⟩ := Quotient.exact h
  cases t with
  | identity => have h : some 0 = (none : Option Nat) := hn n (Nat.le_refl n); cases h
  | values f => exact ⟨n, hn⟩

theorem germ_of_finite {t : DoubleTrace} (h : FiniteSupport t) :
    germ t = germ identity := by
  cases t with
  | identity => rfl
  | values f => exact Quotient.sound h

end DoubleTrace

/-- A commuting square with the unique lifting property of Pierce 2.10.3
and 2.11.5. A trace can be prescribed when it belongs to the indicated
trace domain and has the required projection. -/
structure TraceSquare {X P Y Q : Type} (project : X → P) (trace : X → Y)
    (projectBelow : Y → Q) (traceProjected : P → Q) (admissible : Y → Prop) : Prop where
  commute : ∀ x, traceProjected (project x) = projectBelow (trace x)
  trace_admissible : ∀ x, admissible (trace x)
  lift : ∀ p y, admissible y → traceProjected p = projectBelow y →
    ∃ z, project z = p ∧ trace z = y ∧
      ∀ z', project z' = p → trace z' = y → z' = z

theorem TraceSquare.ext {X P Y Q : Type} {project : X → P} {trace : X → Y}
    {projectBelow : Y → Q} {traceProjected : P → Q} {admissible : Y → Prop}
    (S : TraceSquare project trace projectBelow traceProjected admissible)
    {x y} (hp : project x = project y) (ht : trace x = trace y) : x = y := by
  obtain ⟨z, _, _, hz⟩ := S.lift _ _ (S.trace_admissible y) (S.commute y)
  exact (hz x hp ht).trans (hz y rfl rfl).symm

/-- The two adjacent Pierce lifting squares. The upper left corner is the
inverse image of the chosen projected monoid. The restriction to admissible
bottom traces reflects the three allowed types of functions in N⁰.
Every trace with finite support is admissible. -/
structure TraceTower (Label Projected : Type) [Zero Projected]
    (project : Label → Projected) (trace : Label → DoubleTrace) where
  Lower : Type
  LowerProjected : Type
  lowerZero : LowerProjected
  project₁ : Lower → LowerProjected
  trace₁ : Lower → DoubleTrace
  trace₂ : Label → Lower
  projectedTrace₁ : LowerProjected → DoubleTrace.Germ
  projectedTrace₂ : Projected → LowerProjected
  lowerSquare : TraceSquare project₁ trace₁ DoubleTrace.germ projectedTrace₁ DoubleTrace.Admissible
  upperSquare : TraceSquare project trace₂ project₁ projectedTrace₂ (fun _ => True)
  trace_comp : ∀ x, trace x = trace₁ (trace₂ x)
  projectedTrace₁_zero : projectedTrace₁ lowerZero = DoubleTrace.germ .identity
  projectedTrace₂_zero : projectedTrace₂ 0 = lowerZero

namespace TraceTower
variable {Label Projected : Type} [Zero Projected]
  {project : Label → Projected} {trace : Label → DoubleTrace}
  (tower : TraceTower Label Projected project trace)

include tower

/-- Commutation for the outside rectangle. -/
theorem germ_trace (x : Label) :
    DoubleTrace.germ (trace x) = tower.projectedTrace₁ (tower.projectedTrace₂ (project x)) := by
  rw [tower.trace_comp, tower.upperSquare.commute, tower.lowerSquare.commute]

/-- Apply uniqueness first at level one and then at level two. -/
theorem label_ext {x y} (hp : project x = project y) (ht : trace x = trace y) : x = y := by
  apply tower.upperSquare.ext hp
  apply tower.lowerSquare.ext
  · rw [← tower.upperSquare.commute, ← tower.upperSquare.commute, hp]
  · simpa only [tower.trace_comp] using ht

/-- At a positive normalized block, equality of the upper projections gives
eventual equality with the full trace. -/
theorem trace_mod_finite {x y} (hp : project x = project y)
    (hFull : trace y = DoubleTrace.full) : (trace x).EventuallyFull := by
  apply DoubleTrace.eventuallyFull_of_germ
  rw [← hFull, tower.germ_trace, tower.germ_trace, hp]

/-- Lift a finite-support change above zero first in N¹ and then in N². -/
theorem lift_finite_trace (h : DoubleTrace) (hf : h.FiniteSupport) :
    ∃ v, project v = 0 ∧ trace v = h := by
  have compatible := tower.projectedTrace₁_zero.trans (DoubleTrace.germ_of_finite hf).symm
  obtain ⟨d, pd, td, _⟩ :=
    tower.lowerSquare.lift tower.lowerZero h (DoubleTrace.finite_admissible hf) compatible
  obtain ⟨v, pv, tv, _⟩ :=
    tower.upperSquare.lift 0 d trivial (tower.projectedTrace₂_zero.trans pd.symm)
  exact ⟨v, pv, (tower.trace_comp v).trans ((congrArg tower.trace₁ tv).trans td)⟩

end TraceTower
end FaithfulBorel.RigidKetonen

/-! ## Lifting finite decompositions of a germ -/

namespace FaithfulBorel.RigidKetonen.DoubleTrace

private def patch (x : DoubleTrace) (n : Nat) (prefixVal : Nat → Option Nat) : DoubleTrace :=
  values (fun k => match k with
    | none => none
    | some j => if n ≤ j then x.atNat j else prefixVal j)

private theorem germ_patch (x : DoubleTrace) (n : Nat) (v : Nat → Option Nat) :
    germ (patch x n v) = germ x :=
  Quotient.sound ⟨n,fun j hj => by simp [patch,atNat,hj]⟩

private theorem patch_allowed {x : DoubleTrace} (hx : x.Admissible)
    (n : Nat) (v : Nat → Option Nat) : (patch x n v).Admissible := by
  cases x with
  | identity =>
    exact Or.inl ⟨n, fun k hk => by simp [atNat,hk]⟩
  | values f =>
    rcases hx with ⟨m,hm⟩ | ⟨_,m,hm⟩ | ⟨_,ht⟩
    · left
      exact ⟨max n m, fun k hk => by
        simpa only [patch, ite_eq_left (show n ≤ k by omega),atNat] using hm k (by omega)⟩
    · right; left
      exact ⟨rfl,max n m,fun k hk => by
        simpa only [patch,ite_eq_left (show n ≤ k by omega),atNat] using hm k (by omega)⟩
    · right; right
      refine ⟨rfl,fun b => ?_⟩
      obtain ⟨m,hm⟩ := ht b
      exact ⟨max n m,fun k hk => by
        simpa only [patch,ite_eq_left (show n ≤ k by omega),atNat] using hm k (by omega)⟩

/-- Lift two prescribed admissible germ classes along Π₀ to any admissible
    total. Outside one finite initial segment the representatives already sum
    correctly. A total with finite support allows the whole sum in one part,
    including the case of Pierce's adjoined identity. -/
theorem lift_binary (t a b : LevelZero) (h : germ t.val = germ a.val + germ b.val) :
    ∃ u v : LevelZero, germ u.val = germ a.val ∧ germ v.val = germ b.val ∧ u+v=t := by
  by_cases hf : t.val.FiniteSupport
  · have ht : germ t.val = 0 := germ_of_finite hf
    obtain ⟨ha,hb⟩ := MonoidLaws.conical _ _ (h.symm.trans ht)
    exact ⟨t,0,ht.trans ha.symm,hb.symm,MonoidLaws.add_zero _⟩
  rcases t with ⟨t,ht⟩
  cases t with
  | identity => exact False.elim (hf trivial)
  | values f =>
    have hω : f none = none := by
      rcases ht with he | ⟨h₁,_⟩ | ⟨h₁,_⟩
      · exact False.elim (hf he)
      · exact h₁
      · exact h₁
    obtain ⟨n,hn⟩ := Quotient.exact (show germ (values f) = germ (plus a.val b.val) from h)
    let u : LevelZero := ⟨patch a.val n (fun j => f (some j)),patch_allowed a.property _ _⟩
    let v : LevelZero := ⟨patch b.val n (fun _ => some 0),patch_allowed b.property _ _⟩
    refine ⟨u,v,germ_patch _ _ _,germ_patch _ _ _,Subtype.ext ?_⟩
    apply congrArg values
    funext k
    cases k with
    | none => exact hω.symm
    | some k =>
      by_cases hk : n ≤ k
      · have he := hn k hk
        rw [atNat_plus] at he
        change f (some k) = sumAt _ _ at he; simpa only [u,v,patch,plus,ite_eq_left hk] using he.symm
      · change sumAt (if n ≤ k then a.val.atNat k else f (some k))
            (if n ≤ k then b.val.atNat k else some 0) = f (some k)
        rw [ite_eq_right hk,ite_eq_right hk]
        cases f (some k) <;> rfl

def wordTotal : List DoubleTrace → DoubleTrace
  | [] => identity
  | x::xs => plus x (wordTotal xs)

def germTotal : List Germ → Germ
  | [] => 0
  | x::xs => x + germTotal xs

theorem wordTotal_one (x : DoubleTrace) : wordTotal [x] = x := by cases x <;> rfl

private theorem germ_total_map (xs : List LevelZero) :
    germ (wordTotal (xs.map Subtype.val)) = germTotal (xs.map (fun x => germ x.val)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,wordTotal,germTotal,germ_add,ih]

private theorem total_admissible (xs : List LevelZero) :
    (wordTotal (xs.map Subtype.val)).Admissible := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact plus_admissible x.property ih

/-- A word of admissible representatives can be adjusted coordinatewise
    without changing its projected word, to achieve any compatible total. -/
private theorem lift_representatives (zs : List LevelZero) (hne : zs ≠ []) (t : LevelZero)
    (h : germ t.val = germTotal (zs.map (fun z => germ z.val))) :
    ∃ ys : List LevelZero, ys.map (fun z => germ z.val) = zs.map (fun z => germ z.val) ∧
      wordTotal (ys.map Subtype.val) = t.val := by
  induction zs generalizing t with
  | nil => exact False.elim (hne rfl)
  | cons z zs ih =>
    cases zs with
    | nil =>
      have he : germ t.val = germ z.val := by
        simpa only [List.map_cons,List.map_nil,germTotal,MonoidLaws.add_zero] using h
      exact ⟨[t], by simp [he],wordTotal_one _⟩
    | cons z' rest =>
      let tail := z'::rest
      let v : LevelZero := ⟨wordTotal (tail.map Subtype.val),total_admissible tail⟩
      have hv : germ v.val = germTotal (tail.map (fun x => germ x.val)) := germ_total_map tail
      have he : germ t.val = germ z.val + germ v.val := by rw [hv]; exact h
      obtain ⟨a,b,ha,hb,hab⟩ := lift_binary t z v he
      obtain ⟨bs,hbs,hbt⟩ := ih (by simp) b (hb.trans hv)
      exact ⟨a::bs, by simp only [List.map_cons,ha,hbs], by
        change plus a.val (wordTotal (bs.map Subtype.val)) = t.val
        rw [hbt]
        exact congrArg Subtype.val hab⟩

private theorem representatives (qs : List Germ)
    (h : ∀ q ∈ qs, ∃ u : LevelZero, germ u.val = q) :
    ∃ us : List LevelZero, us.map (fun u => germ u.val) = qs := by
  induction qs with
  | nil => exact ⟨[],rfl⟩
  | cons q qs ih =>
    obtain ⟨u,hu⟩ := h q (by simp)
    obtain ⟨us,hus⟩ := ih (fun r hr => h r (by simp [hr]))
    exact ⟨u::us, by simp only [List.map_cons,hu,hus]⟩

/-- Realize every nonempty finite word in the quotient of N⁰. This proves
    surjectivity of the coordinate projection of the explicit pullback. -/
theorem realize_germ_word (t : LevelZero) (qs : List Germ) (hn : qs ≠ [])
    (h : germTotal qs = germ t.val) (domain : ∀ q ∈ qs, ∃ u : LevelZero, germ u.val = q) :
    ∃ xs : List DoubleTrace, xs.map germ = qs ∧ wordTotal xs=t.val ∧ ∀ x ∈ xs, x.Admissible := by
  obtain ⟨zs,hz⟩ := representatives qs domain
  have hne : zs ≠ [] := fun e => hn (by rw [← hz,e]; rfl)
  obtain ⟨ys,hy,ht⟩ := lift_representatives zs hne t (by rw [hz]; exact h.symm)
  refine ⟨ys.map Subtype.val,by simpa only [List.map_map,Function.comp_def] using hy.trans hz,ht,?_⟩
  intro x hx
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  exact u.property

end FaithfulBorel.RigidKetonen.DoubleTrace

/-! ## Pierces inverse-image formula for partition labels -/

namespace FaithfulBorel.RigidKetonen

namespace PartitionLift

variable {X P Y Q : Type}

/-- The inverse-image formula in Pierce, Chapter 21, Propositions 2.10.3
    (printed p. 823) and 2.11.5 (pp. 825–826). At level one we restrict
    the entries to N⁰; at level two the entries already belong to N¹. -/
def pull (π : Y → Q) (total : List Y → Y) (admissible : Y → Prop)
    (target : List Q → Prop) (t : Y) (xs : List Y) : Prop :=
  target (xs.map π) ∧ total xs = t ∧ ∀ x ∈ xs, admissible x

/-- Pierce's Π₁ and Π₂ are direct images under coordinatewise projection. -/
def image (π : Y → Q) (A : List Y → Prop) (qs : List Q) : Prop :=
  ∃ xs, A xs ∧ xs.map π = qs

/-- An equality of predicates is forced by equality on every finite word. -/
theorem image_pull (π : Y → Q) (total : List Y → Y) (admissible : Y → Prop)
    (B : List Q → Prop) (t : Y)
    (realize : ∀ qs, B qs → ∃ xs, xs.map π = qs ∧ total xs = t ∧ ∀ x ∈ xs, admissible x) :
    image π (pull π total admissible B t) = B := by
  funext qs
  apply propext
  constructor
  · rintro ⟨xs,h,rfl⟩; exact h.1
  · intro h
    obtain ⟨xs,hq,ht,ha⟩ := realize qs h
    exact ⟨xs, ⟨hq.symm ▸ h,ht,ha⟩, hq⟩

/-- The saturation clause (i) in Definitions 2.8.4 and 2.11.1 determines
    each source partition set uniquely from its coordinatewise image and sum. -/
theorem recover (π : Y → Q) (total : List Y → Y) (adm : Y → Prop)
    (A : List Y → Prop) (t : Y)
    (sum : ∀ xs, A xs → total xs=t)
    (allowed : ∀ xs, A xs → ∀ x ∈ xs, adm x)
    (saturated : ∀ xs ys, A xs → ys.map π=xs.map π → total ys=total xs →
      (∀ y ∈ ys, adm y) → A ys) :
    A = pull π total adm (image π A) t := by
  funext ys
  apply propext
  constructor
  · intro h
    exact ⟨⟨ys,h,rfl⟩, sum ys h, allowed ys h⟩
  · rintro ⟨⟨xs,hx,hq⟩,ht,ha⟩
    exact saturated xs ys hx hq.symm (ht.trans (sum xs hx).symm) ha

/-- The local obligations for interpreting two families as sets of finite
    partitions. `Valid` is membership in Pierce's derived submonoid (with
    its countability, collection, refinement, splitting, and, at level two,
    hierarchy clauses). The input `pull_valid` concerns the single explicit
    predicate above; `represent` presents every valid predicate as a label. -/
structure Data (project : X → P) (trace : X → Y) (π : Y → Q) (τ : P → Q)
    (adm : Y → Prop) (below : P → List Q → Prop) (total : List Y → Y) where
  source : X → List Y → Prop
  source_ext : ∀ {x y}, source x = source y → x=y
  source_one : ∀ x, source x [trace x]
  source_total : ∀ x w, source x w → total w = trace x
  source_allowed : ∀ x w, source x w → ∀ y ∈ w, adm y
  image_project : ∀ x, below (project x) = image π (source x)
  saturated : ∀ x u v, source x u → v.map π=u.map π → total v=total u →
    (∀ y ∈ v, adm y) → source x v
  Valid : (List Y → Prop) → Prop
  represent : ∀ B, Valid B → ∃ x, source x=B
  pull_valid : ∀ p t, adm t → τ p = π t → Valid (pull π total adm (below p) t)

namespace Data

variable {project : X → P} {trace : X → Y} {π : Y → Q} {τ : P → Q}
  {adm : Y → Prop} {below : P → List Q → Prop} {total : List Y → Y}
  (D : Data project trace π τ adm below total)

theorem reconstruction (x : X) :
    D.source x = pull π total adm (below (project x)) (trace x) := by
  rw [D.image_project]
  exact recover π total adm _ _ (D.source_total x) (D.source_allowed x) (D.saturated x)

/-- Both adjacent trace squares now follow from finite partitions, including
    uniqueness of the lift and commutation of trace and projection. -/
theorem square (D : Data project trace π τ adm below total) (target_ext : ∀ {p q}, below p = below q → p=q)
    (target_one : ∀ p q, below p [q] ↔ τ p = q) (total_one : ∀ y, total [y] = y)
    (realize : ∀ p t, adm t → τ p = π t → ∀ qs, below p qs →
      ∃ xs, xs.map π=qs ∧ total xs=t ∧ ∀ x ∈ xs, adm x) : TraceSquare project trace π τ adm where
  commute x := by
    apply (target_one (project x) (π (trace x))).mp
    rw [D.image_project]
    exact ⟨[trace x],D.source_one x,rfl⟩
  trace_admissible x := D.source_allowed x [trace x] (D.source_one x) (trace x) (by simp)
  lift p t ht hc := by
    let B := pull π total adm (below p) t
    obtain ⟨x,hx⟩ := D.represent B (D.pull_valid p t ht hc)
    have hproject : project x = p := target_ext (by
      rw [D.image_project, hx]
      exact image_pull π total adm _ _ (realize p t ht hc))
    have hone : B [t] := ⟨(target_one p _).mpr hc, total_one _, by simpa using ht⟩
    have htrace : trace x = t := (D.source_total x [t] (hx.symm ▸ hone)).symm.trans (total_one _)
    refine ⟨x,hproject,htrace,?_⟩
    intro z hp hz
    apply D.source_ext
    rw [D.reconstruction z,hp,hz,hx]

end Data
end PartitionLift
end FaithfulBorel.RigidKetonen

/-! ## The initial submodel and duplication of the full trace -/

namespace FaithfulBorel.RigidKetonen.InitialSubmodel

open DecompositionProfiles (total profilePlus)
open DoubleTrace (Germ)

abbrev w : Germ := DoubleTrace.germ DoubleTrace.full

theorem w_ne_zero : w ≠ 0 := by
  intro h
  exact DoubleTrace.eventuallyFull_of_germ (t := .identity) h.symm

theorem w_add_w : w+w = w :=
  (DoubleTrace.germ_add _ _).symm.trans (congrArg DoubleTrace.germ (DoubleTrace.plus_full _))

variable {M : Type} [Add M] [Zero M] [MonoidLaws M]

/-- Every nonzero element starts with the full trace, including idempotents. -/
noncomputable def trace {A : Type} [Zero A] (x : A) : Germ := by
  classical exact if x=0 then 0 else w

omit [Add M] [MonoidLaws M] in
theorem trace_zero : trace (0 : M) = 0 := by simp [trace]
omit [Add M] [MonoidLaws M] in
theorem trace_positive {x : M} (h : x ≠ 0) : trace x = w := by simp [trace, h]

theorem trace_add (x y : M) : trace (x+y) = trace x + trace y := by
  by_cases hx : x=0
  · subst x; rw [MonoidLaws.zero_add, trace_zero, MonoidLaws.zero_add]
  by_cases hy : y=0
  · subst y; rw [MonoidLaws.add_zero, trace_zero, MonoidLaws.add_zero]
  have h : x+y ≠ 0 := fun hz => hx ((MonoidLaws.conical _ _ hz).1)
  rw [trace_positive h, trace_positive hx, trace_positive hy, w_add_w]

def Bit (t : Germ) : Prop := t = 0 ∨ t = w

private theorem bit_add {x y : Germ} (hx : Bit x) (hy : Bit y) : Bit (x+y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [Bit, MonoidLaws.zero_add, MonoidLaws.add_zero, w_add_w]

private theorem bit_total (xs : List Germ) (h : ∀ x ∈ xs, Bit x) : Bit (total xs) := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih => exact bit_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- At a positive input the words are precisely the binary words with at
least one w. At zero all entries are zero. Empty words are excluded. -/
def Value {A : Type} [Zero A] (e : A) (word : List Germ) : Prop :=
  word ≠ [] ∧ (∀ x ∈ word, Bit x) ∧ total word = trace e

theorem single {A : Type} [Zero A] (e : A) : Value e [trace e] := by
  have h : Bit (trace e) := by
    classical
    by_cases he : e = 0 <;> simp [trace, he, Bit]
  exact ⟨by simp, by simpa using h, MonoidLaws.add_zero _⟩

omit [Add M] [MonoidLaws M] in
theorem reflects_zero {a : M} (h : Value a = Value (0 : M)) : a=0 := by
  apply Classical.byContradiction
  intro hn
  have hv := single a
  rw [h] at hv
  have he := hv.2.2
  exact w_ne_zero (by simpa only [total, MonoidLaws.add_zero, trace_positive hn, trace_zero] using he)

local instance : Std.Associative (α := Germ) (· + ·) := ⟨MonoidLaws.add_assoc⟩
local instance : Std.Commutative (α := Germ) (· + ·) := ⟨MonoidLaws.add_comm⟩

private theorem total_pairs (pairs : List (Germ × Germ)) :
    total (pairs.map (fun p => p.1+p.2)) = total (pairs.map Prod.fst) + total (pairs.map Prod.snd) := by
  induction pairs with
  | nil => exact (MonoidLaws.zero_add _).symm
  | cons p ps ih => simp only [List.map_cons, total, ih]; ac_rfl

theorem subadditive {e f : M} {word} (h : profilePlus (Value e) (Value f) word) :
    Value (e+f) word := by
  obtain ⟨ps, he, hf, rfl⟩ := h
  refine ⟨fun hz => he.1 (by simp [List.map_eq_nil_iff.mp hz]), ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact bit_add (he.2.1 _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
      (hf.2.1 _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
  · exact (total_pairs ps).trans (by rw [he.2.2, hf.2.2, trace_add])

/-- The additional duplication clause in the supplied manuscript's
submodel definition applies even when the tail of the word is empty. -/
theorem duplicate {A : Type} [Zero A] {e : A} {xs : List Germ} (h : Value e (w::xs)) :
    Value e (w::w::xs) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro t ht
    exact h.2.1 t (by simpa using ht)
  · change w + (w + total xs) = trace e
    rw [← MonoidLaws.add_assoc, w_add_w]
    exact h.2.2

private theorem total_append (xs ys : List Germ) : total (xs++ys) = total xs + total ys := by
  induction xs with
  | nil => exact (MonoidLaws.zero_add _).symm
  | cons x xs ih =>
    change x + total (xs++ys) = (x+total xs)+total ys
    rw [ih, MonoidLaws.add_assoc]

private theorem total_flatten (parts : List (List Germ)) :
    total (parts.map total) = total parts.flatten := by
  induction parts with
  | nil => rfl
  | cons xs rest ih => simp only [List.map_cons, total, List.flatten_cons, total_append, ih]

private theorem total_perm {xs ys : List Germ} (h : xs.Perm ys) : total xs = total ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (x + ·) ih
  | swap x y rest => change y+(x+total rest) = x+(y+total rest); ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

/-- Collection groups entries after any permutation; empty groups insert zeros. -/
theorem collect {A : Type} [Zero A] {e : A} {xs : List Germ} (h : Value e xs)
    (parts : List (List Germ)) (hn : parts ≠ []) (perm : parts.flatten.Perm xs) :
    Value e (parts.map total) := by
  refine ⟨fun he => hn (List.map_eq_nil_iff.mp he), ?_, (total_flatten parts).trans ((total_perm perm).trans h.2.2)⟩
  intro x hx
  obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hx
  exact bit_total ys (fun t ht => h.2.1 _ (perm.mem_iff.mp (List.mem_flatten.mpr ⟨ys,hy,ht⟩)))

private noncomputable def wordCode : List Germ → Nat
  | [] => 0
  | t::xs => by classical exact if t=0 then 2*wordCode xs+1 else 2*wordCode xs+2

private theorem wordCode_inj {xs ys : List Germ} (hx : ∀ t ∈ xs, Bit t)
    (hy : ∀ t ∈ ys, Bit t) (h : wordCode xs = wordCode ys) : xs = ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [wordCode] at h; split at h <;> omega
  | cons x xs ih =>
    cases ys with
    | nil => simp only [wordCode] at h; split at h <;> omega
    | cons y ys =>
      have ax := hx x (by simp)
      have ay := hy y (by simp)
      have tx := ih (fun t ht => hx t (by simp [ht])) (ys := ys) (fun t ht => hy t (by simp [ht]))
      rcases ax with rfl | rfl <;> rcases ay with rfl | rfl <;>
        simp only [wordCode, ite_true, w_ne_zero, ite_false] at h <;>
        first | exact congrArg _ (tx (by omega)) | omega

theorem countable {A : Type} [Zero A] (e : A) : CountableIndex {xs // Value e xs} := by
  classical
  let decode (n : Nat) : {xs // Value e xs} :=
    if h : ∃ xs, Value e xs ∧ wordCode xs = n then ⟨h.choose, h.choose_spec.1⟩
    else ⟨[trace e], single e⟩
  refine ⟨decode, fun x => ⟨wordCode x.val, ?_⟩⟩
  have h : ∃ ys, Value e ys ∧ wordCode ys = wordCode x.val := ⟨x.val, x.property, rfl⟩
  apply Subtype.ext
  simp only [decode, dite_eq_left h]
  exact wordCode_inj h.choose_spec.1.2.1 x.property.2.1 h.choose_spec.2

end FaithfulBorel.RigidKetonen.InitialSubmodel

/-! ## Descent of a factor label -/

namespace FaithfulBorel.RigidKetonen

/-- The input at the interface between the Pierce construction and rigid
factor descent. `Label` represents N₁, `Projected` its projected monoid N,
and `lift` is Γ₂ after embedding M in N. The trace separation and lifting
fields are the two-level forms of Propositions 2.10.3 and 2.11.5.
`ScatteredPiece` represents superatomic factors of height below ω.
Its absorption is the Stone-space classification applied to the chosen
positive blocks. `factor_decomposition` is Proposition `prop:new` of the TeX. -/
structure PierceData (M : Type) [Add M] [Zero M] where
  Label : Type
  [labelAdd : Add Label]
  [labelZero : Zero Label]
  Projected : Type
  [projectedAdd : Add Projected]
  [projectedZero : Zero Projected]
  projected_zero_add : ∀ x : Projected, 0 + x = x
  projected_add_zero : ∀ x : Projected, x + 0 = x
  blocks : Family Label
  embed : M → Projected
  embed_inj : ∀ {a b}, embed a = embed b → a = b
  embed_add : ∀ a b, embed (a + b) = embed a + embed b
  embed_zero : embed 0 = 0
  pure_image : ∀ {a b : M} {u : Projected}, embed a + u = embed b →
    ∃ t, embed t = u
  lift : M → Label
  lift_zero : lift 0 = 0
  lift_add : ∀ a b, lift (a + b) = lift a + lift b
  project : Label → Projected
  project_add : ∀ x y, project (x + y) = project x + project y
  project_lift : ∀ a, project (lift a) = embed a
  trace : Label → DoubleTrace
  trace_add : ∀ x y, trace (x + y) = DoubleTrace.plus (trace x) (trace y)
  trace_lift : ∀ t, t ≠ 0 → trace (lift t) = DoubleTrace.full
  tower : TraceTower Label Projected project trace
  ScatteredPiece : Structure → Prop
  scattered_absorbed : ∀ S, ScatteredPiece S → ∀ t, t ≠ 0 →
    Isomorphic (Times S (blocks.algebra (lift t))) (blocks.algebra (lift t))
  factor_decomposition : ∀ {a b}, a ≠ 0 → b ≠ 0 → ∀ D : Structure, Boolean D →
    Isomorphic (blocks.algebra (lift b)) (Times (blocks.algebra (lift a)) D) →
    ∃ u S, lift a + u = lift b ∧ ScatteredPiece S ∧
      Isomorphic D (Times (blocks.algebra u) S)

attribute [instance] PierceData.labelAdd PierceData.labelZero
  PierceData.projectedAdd PierceData.projectedZero

namespace PierceData

variable {M : Type} [Add M] [Zero M] (P : PierceData M)

def family : Family M where
  algebra a := P.blocks.algebra (P.lift a)
  boolean a := P.blocks.boolean (P.lift a)
  zero_trivial := by
    change (P.blocks.algebra (P.lift 0)).bot = (P.blocks.algebra (P.lift 0)).top
    rw [P.lift_zero]
    exact P.blocks.zero_trivial
  product_iso a b := by
    simpa only [P.lift_add] using P.blocks.product_iso (P.lift a) (P.lift b)
  separates := by
    intro a b h
    apply P.embed_inj
    simpa only [P.project_lift] using congrArg P.project (P.blocks.separates h)

/-- A block whose label projects to zero disappears in every positive
normalized block. This follows from the projection and the full double trace. -/
theorem kernel_absorbed {v : P.Label} (hv : P.project v = 0) {s : M} (hs : s ≠ 0) :
    Isomorphic (Times (P.blocks.algebra v) (P.family.algebra s)) (P.family.algebra s) := by
  have eqLabel : v + P.lift s = P.lift s := by
    apply P.tower.label_ext
    · rw [P.project_add, hv, P.projected_zero_add]
    · rw [P.trace_add, P.trace_lift s hs, DoubleTrace.plus_full]
  simpa only [family, eqLabel] using P.blocks.product_iso v (P.lift s)

/-- Equal projected labels allow a positive normalized representative to be
recovered exactly by adding one zero-projection label. -/
theorem correct_positive {u : P.Label} {t : M}
    (ht : t ≠ 0) (hu : P.project u = P.embed t) :
    ∃ v, P.project v = 0 ∧ u + v = P.lift t := by
  have same : P.project u = P.project (P.lift t) := hu.trans (P.project_lift t).symm
  obtain ⟨h, hf, hh⟩ := DoubleTrace.exists_correction (P.tower.trace_mod_finite same (P.trace_lift t ht))
  obtain ⟨v, hv, htrace⟩ := P.tower.lift_finite_trace h hf
  refine ⟨v, hv, P.tower.label_ext ?_ ?_⟩
  · rw [P.project_add, hv, P.projected_add_zero, same]
  · rw [P.trace_add, htrace, hh, P.trace_lift t ht]

theorem positiveFactors : PositiveFactors P.family := by
  intro a b ha hb D hD decomposition
  obtain ⟨u, S, hab, hS, hDS⟩ := P.factor_decomposition ha hb D hD decomposition
  have imageEq : P.embed a + P.project u = P.embed b := by
    simpa only [P.project_add, P.project_lift] using congrArg P.project hab
  obtain ⟨t, ht⟩ := P.pure_image imageEq
  have addEq : a + t = b := by
    apply P.embed_inj
    rw [P.embed_add, ht, imageEq]
  refine ⟨t, addEq, ?_, ?_⟩
  · intro ht0 s hs
    have hu0 : P.project u = 0 := ht.symm.trans (ht0 ▸ P.embed_zero)
    exact (hDS.prod (Isomorphic.refl _)).trans
      ((prodAssoc _ _ _).trans
        (((Isomorphic.refl _).prod (P.scattered_absorbed S hS s hs)).trans
          (P.kernel_absorbed hu0 hs)))
  · intro htPos
    obtain ⟨v, hv, huv⟩ := P.correct_positive htPos ht.symm
    refine ⟨P.blocks.algebra v, boolean_of_countable (P.blocks.boolean v), ?_,
      fun s hs => P.kernel_absorbed hv hs⟩
    have combine : Isomorphic (Times (P.blocks.algebra u) (P.blocks.algebra v))
        (P.family.algebra t) := by
      change Isomorphic _ (P.blocks.algebra (P.lift t))
      rw [← huv]
      exact P.blocks.product_iso _ _
    have reorder : Isomorphic (Times (Times (P.blocks.algebra u) S) (P.blocks.algebra v))
        (Times S (Times (P.blocks.algebra u) (P.blocks.algebra v))) :=
      (((prodComm _ _).prod (Isomorphic.refl _))).trans (prodAssoc _ _ _)
    exact (hDS.prod (Isomorphic.refl _)).trans
      (reorder.trans (((Isomorphic.refl S).prod combine).trans
        (P.scattered_absorbed S hS t htPos)))

end PierceData
end FaithfulBorel.RigidKetonen

/-! ## Restriction to a pure submonoid -/

namespace FaithfulBorel.RigidKetonen

namespace PierceData

variable {M N : Type} [Add M] [Zero M] [Add N] [Zero N]

def projectedEmbedding (P : PierceData N) : PureEmbedding N P.Projected where
  toFun := P.embed
  injective := P.embed_inj
  map_add := P.embed_add
  map_zero := P.embed_zero
  pure := P.pure_image

/-- Restrict the Pierce construction along a pure embedding. The family at
`a` is exactly the old family at `i.toFun a`. The same ambient labels,
correction blocks and finite-height pieces witness the restricted facts. -/
def restrict (P : PierceData N) (i : PureEmbedding M N) : PierceData M where
  Label := P.Label
  labelAdd := P.labelAdd
  labelZero := P.labelZero
  Projected := P.Projected
  projectedAdd := P.projectedAdd
  projectedZero := P.projectedZero
  projected_zero_add := P.projected_zero_add
  projected_add_zero := P.projected_add_zero
  blocks := P.blocks
  embed := (P.projectedEmbedding.comp i).toFun
  embed_inj := (P.projectedEmbedding.comp i).injective
  embed_add := (P.projectedEmbedding.comp i).map_add
  embed_zero := (P.projectedEmbedding.comp i).map_zero
  pure_image := (P.projectedEmbedding.comp i).pure
  lift := fun a => P.lift (i.toFun a)
  lift_zero := (congrArg P.lift i.map_zero).trans P.lift_zero
  lift_add a b := (congrArg P.lift (i.map_add a b)).trans (P.lift_add _ _)
  project := P.project
  project_add := P.project_add
  project_lift a := P.project_lift (i.toFun a)
  trace := P.trace
  trace_add := P.trace_add
  trace_lift a ha := P.trace_lift (i.toFun a) (i.map_ne_zero ha)
  tower := P.tower
  ScatteredPiece := P.ScatteredPiece
  scattered_absorbed S hS a ha := P.scattered_absorbed S hS (i.toFun a) (i.map_ne_zero ha)
  factor_decomposition ha hb D hD split :=
    P.factor_decomposition (i.map_ne_zero ha) (i.map_ne_zero hb) D hD split

theorem restrict_algebra (P : PierceData N) (i : PureEmbedding M N) (a : M) :
    (P.restrict i).family.algebra a = P.family.algebra (i.toFun a) := rfl

end PierceData
end FaithfulBorel.RigidKetonen

/-! ## Uniform blocks and finite-height scattered factors -/

namespace FaithfulBorel.RigidKetonen

/-- Boolean orders obtained from represented blocks by isomorphisms, finite
products and direct factors. On Stone spaces these are finite disjoint
unions and clopen pieces of the represented spaces. -/
inductive ClopenFactor {L : Type} (block : L → Structure) : Structure → Prop where
  | whole (a : L) : ClopenFactor block (block a)
  | congr {X Y} : ClopenFactor block X → Isomorphic X Y → ClopenFactor block Y
  | prod {X Y} : ClopenFactor block X → ClopenFactor block Y → ClopenFactor block (Times X Y)
  | left {X Y} : ClopenFactor block (Times X Y) → ClopenFactor block X
  | right {X Y} : ClopenFactor block (Times X Y) → ClopenFactor block Y

/-- Heights of clopen pieces of the constructed blocks are at most ω.
Here `none` denotes ω, including when a finite product has height ω. -/
def heightMax : Option Nat → Option Nat → Option Nat
  | some n, some m => some (max n m)
  | _, _ => none

theorem heightMax_omega (r : Option Nat) : heightMax none r = none := by cases r <;> rfl

/-- Boolean and Stone-space inputs of the manuscript's Proposition
`prop:new`. Kernel labels are assigned to the finite disjoint unions and
clopen pieces above. Uniformity includes the trivial algebra as the representative of an
empty kernel. The finite-scattered predicate denotes countable superatomic algebras
of finite Cantor–Bendixson height. -/
structure RankedBlocks (L : Type) [Add L] [Zero L] (trace : L → DoubleTrace) where
  algebra : L → Structure
  boolean : ∀ l, KetonenInterface.CountableBoolean (algebra l)
  zero_trivial : (algebra 0).bot = (algebra 0).top
  kernel : ∀ {X}, ClopenFactor algebra X → L
  whole_label : ∀ a, kernel (.whole a) = a
  iso_label : ∀ {X Y} (x : ClopenFactor algebra X) (y : ClopenFactor algebra Y),
    Isomorphic X Y → kernel x = kernel y
  partition_label : ∀ {X Y} (p : ClopenFactor algebra (Times X Y)),
    kernel p.left + kernel p.right = kernel p
  add_zero : ∀ l : L, l + 0 = l
  /-- On the class generated by the blocks, both Pierce heights are ≤ ω.
  Outside this class their values are unused. The one-element algebra
  has equal heights, so equality includes the trivial case. -/
  nu : Structure → Option Nat
  lambda : Structure → Option Nat
  /-- Proposition 1.6.1(a,b), Handbook III, p. 784. -/
  nu_product : ∀ {X Y}, ClopenFactor algebra X → ClopenFactor algebra Y →
    nu (Times X Y) = heightMax (nu X) (nu Y)
  lambda_product : ∀ {X Y}, ClopenFactor algebra X → ClopenFactor algebra Y →
    lambda (Times X Y) = heightMax (lambda X) (lambda Y)
  FiniteScattered : Structure → Prop
  uniform_block : ∀ a, nu (algebra a) = lambda (algebra a)
  /-- A normalized full-trace block has height ω (`prop:new` in the TeX). -/
  full_height : ∀ a, trace a = DoubleTrace.full → nu (algebra a) = none
  /-- The ranked kernel determines the uniform representative by Stone
  classification (Theorem 1.10.1, pp. 787–788). -/
  classify_uniform : ∀ {X Y} (x : ClopenFactor algebra X) (y : ClopenFactor algebra Y),
    nu X = lambda X → nu Y = lambda Y → kernel x = kernel y → Isomorphic X Y
  /-- Corollary 1.8.2 (p. 786), together with the finite-height bound for
  scattered factors of these blocks. A uniform block splits off a trivial factor. -/
  split_uniform : ∀ {X}, ClopenFactor algebra X →
    ∃ U S, nu U = lambda U ∧ FiniteScattered S ∧ Isomorphic X (Times U S)
  scattered_kernel : ∀ {S} (s : ClopenFactor algebra S), FiniteScattered S → kernel s = 0

namespace RankedBlocks
variable {L : Type} [Add L] [Zero L] {trace : L → DoubleTrace} (R : RankedBlocks L trace)

/-- A finite disjoint union of uniform or empty blocks has equal heights
by the maximum formulas (Pierce, §1.8, p. 785). -/
theorem uniform_product (a b : L) :
    R.nu (Times (R.algebra a) (R.algebra b)) = R.lambda (Times (R.algebra a) (R.algebra b)) := by
  rw [R.nu_product (.whole a) (.whole b), R.lambda_product (.whole a) (.whole b),
    R.uniform_block a, R.uniform_block b]

/-- Every scattered error in the proof is obtained as a direct factor of
a represented algebra. This supplies the domain on which kernel recovery
and uniform classification are available. -/
def ScatteredPiece (S : Structure) : Prop := R.FiniteScattered S ∧ ClopenFactor R.algebra S

/-- Corollary 2.1.4 (p. 810) specialized to the full-trace case. The
disjoint union still has ν = λ = ω, and the scattered factor has empty
kernel. Its ranked kernel therefore has the label of the original block. -/
theorem absorb_scattered (S : Structure) (hS : R.ScatteredPiece S) (a : L)
    (ha : trace a = DoubleTrace.full) : Isomorphic (Times S (R.algebra a)) (R.algebra a) := by
  let A := R.algebra a
  let w : ClopenFactor R.algebra A := .whole a
  let p := w.prod hS.2
  have omegaNu : R.nu A = none := R.full_height a ha
  have omegaLambda : R.lambda A = none := (R.uniform_block a).symm.trans omegaNu
  have unif : R.nu (Times A S) = R.lambda (Times A S) := by
    rw [R.nu_product w hS.2, R.lambda_product w hS.2, omegaNu, omegaLambda,
      heightMax_omega, heightMax_omega]
  have lab := R.partition_label p
  have scattered : R.kernel p.right = 0 := R.scattered_kernel _ hS.1
  rw [scattered, R.add_zero] at lab
  exact (prodComm S A).trans (R.classify_uniform p w unif (R.uniform_block a) lab.symm)

def family : Family L where
  algebra := R.algebra
  boolean := R.boolean
  zero_trivial := R.zero_trivial
  product_iso := by
    intro a b
    let p := (ClopenFactor.whole (block := R.algebra) a).prod (.whole b)
    apply R.classify_uniform p (.whole (a+b)) (R.uniform_product a b) (R.uniform_block (a+b))
    exact (R.partition_label p).symm.trans
      (((congrArg (fun l => l + R.kernel p.right) (R.whole_label a)).trans
        (congrArg (a + ·) (R.whole_label b))).trans (R.whole_label (a+b)).symm)
  separates := by
    intro a b iso
    exact (R.whole_label a).symm.trans
      ((R.iso_label (.whole a) (.whole b) iso).trans (R.whole_label b))

/-- Removing a finite-scattered component preserves the kernel label. Its
uniform complement is isomorphic to the normalized block at that label. -/
theorem split_at_label {D : Structure} (d : ClopenFactor R.algebra D) :
    ∃ S, R.ScatteredPiece S ∧ Isomorphic D (Times (R.algebra (R.kernel d)) S) := by
  obtain ⟨U, S, hU, hS, iso⟩ := R.split_uniform d
  let p := d.congr iso
  have hu : R.kernel p.left = R.kernel d := by
    have add := R.partition_label p
    rw [R.scattered_kernel p.right hS, R.add_zero] at add
    exact add.trans (R.iso_label d p iso).symm
  have identify := R.classify_uniform p.left (.whole (R.kernel d)) hU (R.uniform_block _)
    (hu.trans (R.whole_label _).symm)
  exact ⟨S, ⟨hS, p.right⟩, iso.trans (identify.prod (Isomorphic.refl S))⟩

/-- The factor label is the measure of the complementary kernel clopen.
This uses additivity on the given partition and intrinsic recovery of the
label on its first piece. -/
theorem decompose {a b : L} {D : Structure}
    (iso : Isomorphic (R.algebra b) (Times (R.algebra a) D)) :
    ∃ u S, a + u = b ∧ R.ScatteredPiece S ∧ Isomorphic D (Times (R.algebra u) S) := by
  let p := (ClopenFactor.whole (block := R.algebra) b).congr iso
  have hleft : R.kernel p.left = a := R.whole_label a
  have hprod := (R.iso_label (.whole b) p iso).symm.trans (R.whole_label b)
  have heq := (R.partition_label p).trans hprod
  rw [hleft] at heq
  obtain ⟨S, hS, decomp⟩ := R.split_at_label p.right
  exact ⟨R.kernel p.right, S, heq, hS, decomp⟩

end RankedBlocks

/-- The monoid and trace part of the representation, before choosing
Boolean algebras. The embedding image is pure by the model-chain argument. -/
structure ProjectedLabels (M : Type) [Add M] [Zero M] where
  Label : Type
  [labelAdd : Add Label]
  [labelZero : Zero Label]
  Projected : Type
  [projectedAdd : Add Projected]
  [projectedZero : Zero Projected]
  projected_zero_add : ∀ x : Projected, 0 + x = x
  projected_add_zero : ∀ x : Projected, x + 0 = x
  embedding : PureEmbedding M Projected
  lift : M → Label
  lift_zero : lift 0 = 0
  lift_add : ∀ a b, lift (a+b) = lift a + lift b
  project : Label → Projected
  project_add : ∀ x y, project (x+y) = project x + project y
  project_lift : ∀ a, project (lift a) = embedding.toFun a
  trace : Label → DoubleTrace
  trace_add : ∀ x y, trace (x+y) = DoubleTrace.plus (trace x) (trace y)
  trace_lift : ∀ t, t ≠ 0 → trace (lift t) = DoubleTrace.full
  tower : TraceTower Label Projected project trace

attribute [instance] ProjectedLabels.labelAdd ProjectedLabels.labelZero
  ProjectedLabels.projectedAdd ProjectedLabels.projectedZero

structure RankedRepresentation (M : Type) [Add M] [Zero M] where
  labels : ProjectedLabels M
  blocks : RankedBlocks labels.Label labels.trace

/-- Build the projected representation from the trace diagram and the
ranked-kernel facts. The factor equation and separation of block labels
follow from kernel calculations. -/
def PierceData.ofRankedBlocks {M : Type} [Add M] [Zero M] (R : RankedRepresentation M) :
    PierceData M where
  Label := R.labels.Label
  Projected := R.labels.Projected
  projected_zero_add := R.labels.projected_zero_add
  projected_add_zero := R.labels.projected_add_zero
  blocks := R.blocks.family
  embed := R.labels.embedding.toFun
  embed_inj := R.labels.embedding.injective
  embed_add := R.labels.embedding.map_add
  embed_zero := R.labels.embedding.map_zero
  pure_image := R.labels.embedding.pure
  lift := R.labels.lift
  lift_zero := R.labels.lift_zero
  lift_add := R.labels.lift_add
  project := R.labels.project
  project_add := R.labels.project_add
  project_lift := R.labels.project_lift
  trace := R.labels.trace
  trace_add := R.labels.trace_add
  trace_lift := R.labels.trace_lift
  tower := R.labels.tower
  ScatteredPiece := R.blocks.ScatteredPiece
  scattered_absorbed S hS t ht :=
    R.blocks.absorb_scattered S hS _ (R.labels.trace_lift t ht)
  factor_decomposition _ _ _ _ iso := R.blocks.decompose iso

end FaithfulBorel.RigidKetonen

/-! ## Realizing the normalized profile labels -/

namespace FaithfulBorel.RigidKetonen

open DecompositionProfiles

/-- The remaining concrete data supplied by the limit-model and Stone
    constructions. The upper projected monoid is the literal image of the
    decomposition profiles, and its trace is the unique singleton label.
    The full-germ hypothesis applies only to the embedded initial positives. -/
structure PartitionGeometry (terminal : CountableMonoid) {WordLabel : Type} [Add WordLabel]
    (model : ProfileModel terminal.Carrier WordLabel) (germOfLabel : WordLabel → DoubleTrace.Germ)
    (germWords : WordLabel → List DoubleTrace.Germ → Prop) where
  Label : Type
  [labelAdd : Add Label]
  [labelZero : Zero Label]
  [labelLaws : MonoidLaws Label]
  Lower : Type
  [lowerAdd : Add Lower]
  [lowerZero : Zero Lower]
  [lowerLaws : MonoidLaws Lower]
  project : Label → model.Image
  project_add : ∀ x y, project (x+y) = project x + project y
  project_zero : project 0 = 0
  upperTrace : Label → Lower
  lowerProject : Lower → WordLabel
  lowerTrace : Lower → DoubleTrace
  lowerProject_add : ∀ x y, lowerProject (x+y) = lowerProject x + lowerProject y
  lowerProject_zero : lowerProject 0 = model.label 0
  lowerTrace_add : ∀ x y, lowerTrace (x+y) = DoubleTrace.plus (lowerTrace x) (lowerTrace y)
  lowerTrace_zero : lowerTrace 0 = .identity
  doubleTrace_add : ∀ x y, lowerTrace (upperTrace (x+y)) =
    DoubleTrace.plus (lowerTrace (upperTrace x)) (lowerTrace (upperTrace y))
  lowerPartitions : PartitionLift.Data lowerProject lowerTrace DoubleTrace.germ
    germOfLabel DoubleTrace.Admissible germWords DoubleTrace.wordTotal
  upperPartitions : PartitionLift.Data project upperTrace lowerProject model.trace
    (fun _ => True) (fun p => p.val) DecompositionProfiles.total
  blocks : RankedBlocks Label (fun x => lowerTrace (upperTrace x))

attribute [instance] PartitionGeometry.labelAdd PartitionGeometry.labelZero
  PartitionGeometry.labelLaws PartitionGeometry.lowerAdd
  PartitionGeometry.lowerZero PartitionGeometry.lowerLaws

structure ProfileInterpretation (S terminal : CountableMonoid)
    (inclusion : PureEmbedding S.Carrier terminal.Carrier) {WordLabel : Type} [Add WordLabel]
    (model : ProfileModel terminal.Carrier WordLabel) where
  germOfLabel : WordLabel → DoubleTrace.Germ
  germ_add : ∀ x y, germOfLabel (x+y) = germOfLabel x + germOfLabel y
  germ_zero : germOfLabel (model.label 0) = DoubleTrace.germ .identity
  germ_positive : ∀ x : S.Carrier, x ≠ 0 →
    germOfLabel (model.label (inclusion.toFun x)) = DoubleTrace.germ .full
  germWords : WordLabel → List DoubleTrace.Germ → Prop
  germWords_ext : ∀ {p q}, germWords p = germWords q → p = q
  germWords_one : ∀ p q, germWords p [q] ↔ germOfLabel p = q
  germWords_domain : ∀ p qs, germWords p qs →
    qs ≠ [] ∧ DoubleTrace.germTotal qs = germOfLabel p ∧
      ∀ q ∈ qs, ∃ u : DoubleTrace.LevelZero, DoubleTrace.germ u.val = q
  geometry : PartitionGeometry terminal model germOfLabel germWords

namespace ProfileInterpretation

variable {S U : CountableMonoid} {i : PureEmbedding S.Carrier U.Carrier}
  {W : Type} [Add W] {P : ProfileModel U.Carrier W} (I : ProfileInterpretation S U i P)

theorem lowerSquare : TraceSquare I.geometry.lowerProject I.geometry.lowerTrace DoubleTrace.germ
    I.germOfLabel DoubleTrace.Admissible := by
  apply I.geometry.lowerPartitions.square I.germWords_ext I.germWords_one DoubleTrace.wordTotal_one
  intro p t ht hc qs hp
  obtain ⟨hn,hs,domain⟩ := I.germWords_domain _ _ hp
  exact DoubleTrace.realize_germ_word ⟨t,ht⟩ qs hn (hs.trans hc) domain

private theorem lift_coordinates (ws : List W) (xs : List DoubleTrace)
    (hg : ws.map I.germOfLabel = xs.map DoubleTrace.germ) (ha : ∀ x ∈ xs, x.Admissible) :
    ∃ us : List I.geometry.Lower, us.map I.geometry.lowerProject=ws ∧ us.map I.geometry.lowerTrace=xs := by
  induction ws generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons x xs => simp at hg
  | cons w ws ih =>
    cases xs with
    | nil => simp at hg
    | cons x xs =>
      obtain ⟨head,tail⟩ := List.cons.inj hg
      obtain ⟨u,hu,ht,_⟩ := I.lowerSquare.lift w x (ha _ (by simp)) head
      obtain ⟨us,hus,hts⟩ := ih xs tail (fun y hy => ha y (by simp [hy]))
      exact ⟨u::us, by simp [hu,hus],by simp [ht,hts]⟩

private theorem trace_sum (us : List I.geometry.Lower) :
    I.geometry.lowerTrace (total us) = DoubleTrace.wordTotal (us.map I.geometry.lowerTrace) := by
  induction us with
  | nil => exact I.geometry.lowerTrace_zero
  | cons u us ih => exact (I.geometry.lowerTrace_add _ _).trans (congrArg _ ih)

/-- The common sum of a projected word is also the sum of any prescribed
    lower-level representatives. The seed is the image of the monoid zero. -/
private def labelTotal (ws : List W) : W := ws.foldr (·+·) (P.label 0)

private theorem label_sum (vs : List U.Carrier) :
    P.label (total vs) = labelTotal (P := P) (vs.map P.label) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact (P.add _ _).trans (congrArg _ ih)

private theorem project_sum (us : List I.geometry.Lower) :
    I.geometry.lowerProject (total us) = labelTotal (P := P) (us.map I.geometry.lowerProject) := by
  induction us with
  | nil => exact I.geometry.lowerProject_zero
  | cons u us ih => exact (I.geometry.lowerProject_add _ _).trans (congrArg _ ih)

private theorem germ_sum (ws : List W) : I.germOfLabel (labelTotal (P := P) ws) =
    DoubleTrace.germTotal (ws.map I.germOfLabel) := by
  induction ws with
  | nil => exact I.germ_zero
  | cons w ws ih => exact (I.germ_add _ _).trans (congrArg _ ih)

private theorem realize_upper (s : P.Image) (t : I.geometry.Lower) (hc : P.trace s = I.geometry.lowerProject t)
    (ws : List W) (hm : s.val ws) :
    ∃ us : List I.geometry.Lower, us.map I.geometry.lowerProject=ws ∧ total us=t ∧ ∀ _ ∈ us, True := by
  obtain ⟨a,rfl⟩ := P.profile_surj s
  obtain ⟨vs,hn,hv,rfl⟩ := hm
  rw [P.trace_profile] at hc
  let ws := vs.map P.label
  have hsum : labelTotal (P := P) ws = I.geometry.lowerProject t := by rw [← label_sum,hv,hc]
  have germSum : DoubleTrace.germTotal (ws.map I.germOfLabel) = DoubleTrace.germ (I.geometry.lowerTrace t) := by
    rw [← I.germ_sum, hsum, I.lowerSquare.commute]
  have domains (q) (hq : q ∈ ws.map I.germOfLabel) : ∃ u : DoubleTrace.LevelZero, DoubleTrace.germ u.val=q := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hq
    have word := (I.germWords_one w _).mpr rfl
    exact (I.germWords_domain w _ word).2.2 _ (by simp)
  obtain ⟨xs,hxs,ht,ha⟩ := DoubleTrace.realize_germ_word
    ⟨I.geometry.lowerTrace t,I.lowerSquare.trace_admissible t⟩ (ws.map I.germOfLabel)
    (by simp [ws,hn]) germSum domains
  obtain ⟨us,hu,hut⟩ := I.lift_coordinates ws xs hxs.symm ha
  refine ⟨us,hu,I.lowerSquare.ext ?_ ?_,fun _ _ => trivial⟩
  · rw [I.project_sum,hu,hsum]
  · rw [I.trace_sum,hut,ht]

theorem upperSquare : TraceSquare I.geometry.project I.geometry.upperTrace I.geometry.lowerProject P.trace (fun _ => True) :=
  I.geometry.upperPartitions.square (fun h => Subtype.ext h) P.singleton_iff
    MonoidLaws.add_zero (fun s t _ hc => I.realize_upper s t hc)

def trace (x : I.geometry.Label) := I.geometry.lowerTrace (I.geometry.upperTrace x)

noncomputable def tower : TraceTower I.geometry.Label P.Image I.geometry.project I.trace where
  Lower := I.geometry.Lower
  LowerProjected := W
  lowerZero := P.label 0
  project₁ := I.geometry.lowerProject
  trace₁ := I.geometry.lowerTrace
  trace₂ := I.geometry.upperTrace
  projectedTrace₁ := I.germOfLabel
  projectedTrace₂ := P.trace
  lowerSquare := I.lowerSquare
  upperSquare := I.upperSquare
  trace_comp _ := rfl
  projectedTrace₁_zero := I.germ_zero
  projectedTrace₂_zero := P.trace_profile 0

private theorem positive_lift {x : S.Carrier} (hx : x ≠ 0) :
    ∃ z, I.geometry.project z = (P.embedSubmonoid i).toFun x ∧ I.trace z = .full := by
  have admissible : DoubleTrace.full.Admissible := Or.inr (Or.inl ⟨rfl, 0, fun _ _ => rfl⟩)
  obtain ⟨l,hl,ht,_⟩ := I.lowerSquare.lift (P.label (i.toFun x))
    .full admissible (I.germ_positive x hx)
  have compatible : P.trace ((P.embedSubmonoid i).toFun x) = I.geometry.lowerProject l :=
    (P.trace_profile _).trans hl.symm
  obtain ⟨z,hz,he,_⟩ := I.upperSquare.lift ((P.embedSubmonoid i).toFun x) l trivial compatible
  exact ⟨z,hz,(congrArg I.geometry.lowerTrace he).trans ht⟩

/-- The normalized lift Γ₂, with the adjoined identity at zero. -/
noncomputable def lift (x : S.Carrier) : I.geometry.Label := by
  classical
  exact if h : x = 0 then 0 else (I.positive_lift h).choose

theorem lift_zero : I.lift 0 = 0 := by simp [lift]

theorem project_lift (x : S.Carrier) : I.geometry.project (I.lift x) = (P.embedSubmonoid i).toFun x := by
  classical
  by_cases hx : x=0
  · subst x; rw [I.lift_zero, I.geometry.project_zero, (P.embedSubmonoid i).map_zero]
  · simpa only [lift, dite_eq_right hx] using (I.positive_lift hx).choose_spec.1

theorem trace_lift {x : S.Carrier} (hx : x ≠ 0) : I.trace (I.lift x) = DoubleTrace.full := by
  classical
  simpa only [lift, dite_eq_right hx] using (I.positive_lift hx).choose_spec.2

theorem lift_add (x y : S.Carrier) : I.lift (x+y) = I.lift x + I.lift y := by
  by_cases hx : x=0
  · subst x; rw [MonoidLaws.zero_add, I.lift_zero, MonoidLaws.zero_add]
  by_cases hy : y=0
  · subst y; rw [MonoidLaws.add_zero, I.lift_zero, MonoidLaws.add_zero]
  have hxy : x+y ≠ 0 := fun h => hx ((MonoidLaws.conical _ _ h).1)
  apply I.tower.label_ext
  · rw [I.geometry.project_add, I.project_lift, I.project_lift, I.project_lift, (P.embedSubmonoid i).map_add]
  · rw [I.trace_lift hxy]
    change DoubleTrace.full = I.geometry.lowerTrace (I.geometry.upperTrace (I.lift x + I.lift y))
    rw [I.geometry.doubleTrace_add]
    change DoubleTrace.full = DoubleTrace.plus (I.trace (I.lift x)) (I.trace (I.lift y))
    rw [I.trace_lift hy, DoubleTrace.plus_full]

/-- Pass the actual profile embedding and normalized lifts into the ranked
    Boolean block argument. -/
noncomputable def toRankedRepresentation : RankedRepresentation S.Carrier where
  labels := {
    Label := I.geometry.Label
    Projected := P.Image
    projected_zero_add := MonoidLaws.zero_add
    projected_add_zero := MonoidLaws.add_zero
    embedding := (P.embedSubmonoid i)
    lift := I.lift
    lift_zero := I.lift_zero
    lift_add := I.lift_add
    project := I.geometry.project
    project_add := I.geometry.project_add
    project_lift := I.project_lift
    trace := I.trace
    trace_add := I.geometry.doubleTrace_add
    trace_lift := fun _ h => I.trace_lift h
    tower := I.tower }
  blocks := I.geometry.blocks

end ProfileInterpretation

/-- A terminal model together with its interpretation by trace lifting and ranked blocks. -/
structure ModelInterpretation (S : CountableMonoid) where
  terminal : CountableMonoid
  inclusion : PureEmbedding S.Carrier terminal.Carrier
  WordLabel : Type
  [wordAdd : Add WordLabel]
  model : ProfileModel terminal.Carrier WordLabel
  realization : ProfileInterpretation S terminal inclusion model

attribute [instance] ModelInterpretation.wordAdd

noncomputable def ModelInterpretation.toRankedRepresentation {S : CountableMonoid}
    (I : ModelInterpretation S) : RankedRepresentation S.Carrier :=
  I.realization.toRankedRepresentation

end FaithfulBorel.RigidKetonen

/-! ## Meeting the countably many model requirements -/

namespace FaithfulBorel.RigidKetonen

inductive RequirementKind where
  | split
  | matrix

/-- The bookkeeping hypotheses for the final chain of models. In the
manuscript, stages are models extending the initial special monoid, a split
request consists of an element and a tuple in its model value, and a matrix
request is an equality of two binary sums. The stage type and the meanings
of the two requests are parameters here. -/
structure ModelConstruction (M : CountableMonoid) where
  Stage : Type
  initial : Stage
  extendsStage : Stage → Stage → Prop
  refl : ∀ x, extendsStage x x
  trans : ∀ {x y z}, extendsStage x y → extendsStage y z → extendsStage x z
  Request : Stage → RequirementKind → Type
  enumerate : ∀ origin kind, Nat → Option (Request origin kind)
  exhaustive : ∀ origin kind (r : Request origin kind), ∃ n, enumerate origin kind n = some r
  solved : ∀ origin kind, Request origin kind → Stage → Prop
  persists : ∀ {origin kind} {r : Request origin kind} {x y},
    solved origin kind r x → extendsStage x y → solved origin kind r y
  /-- A single instance of either part of Lemma 2.20.1. Requests still refer
  to their original stage after advancing to the current stage. -/
  extend_one : ∀ {origin current}, extendsStage origin current →
    ∀ kind (r : Request origin kind), ∃ next,
      extendsStage current next ∧ solved origin kind r next
  /-- A countable increasing chain of submodels has an extending stage. -/
  upper_bound : ∀ stages : Nat → Stage, (∀ n, extendsStage (stages n) (stages (n+1))) →
    ∃ u, ∀ n, extendsStage (stages n) u

namespace ModelConstruction
variable {M : CountableMonoid} (C : ModelConstruction M)

private theorem extendOption {origin current : C.Stage} (old : C.extendsStage origin current)
    (kind : RequirementKind) (request : Option (C.Request origin kind)) :
    ∃ next, C.extendsStage current next ∧
      ∀ r, request = some r → C.solved origin kind r next := by
  cases request with
  | none => exact ⟨current, C.refl _, fun _ h => by cases h⟩
  | some r =>
    obtain ⟨next, he, hs⟩ := C.extend_one old kind r
    exact ⟨next, he, fun _ h => by cases h; exact hs⟩

private theorem round_exists {origin current : C.Stage} (old : C.extendsStage origin current)
    (n : Nat) : ∃ next, C.extendsStage current next ∧
      ∀ kind r, C.enumerate origin kind n = some r → C.solved origin kind r next := by
  obtain ⟨mid, midExt, splitSolved⟩ :=
    C.extendOption old .split (C.enumerate origin .split n)
  obtain ⟨next, nextExt, matrixSolved⟩ :=
    C.extendOption (C.trans old midExt) .matrix (C.enumerate origin .matrix n)
  refine ⟨next, C.trans midExt nextExt, ?_⟩
  intro kind r hr
  cases kind with
  | split => exact C.persists (splitSolved r hr) nextExt
  | matrix => exact matrixSolved r hr

/-- An inner ω-chain solves every request from one fixed stage. At the
limit, solutions from all finite rounds persist. -/
theorem saturate (origin : C.Stage) :
    ∃ next, C.extendsStage origin next ∧
      ∀ kind r, C.solved origin kind r next := by
  classical
  let StageAbove := {y : C.Stage // C.extendsStage origin y}
  let step (n : Nat) (x : StageAbove) : StageAbove :=
    ⟨Classical.choose (C.round_exists x.property n),
      C.trans x.property (Classical.choose_spec (C.round_exists x.property n)).1⟩
  let seq : Nat → StageAbove := Nat.rec ⟨origin, C.refl origin⟩ step
  have round (n : Nat) : C.extendsStage (seq n).val (seq (n+1)).val ∧
      ∀ kind r, C.enumerate origin kind n = some r → C.solved origin kind r (seq (n+1)).val :=
    Classical.choose_spec (C.round_exists (seq n).property n)
  obtain ⟨limit, hlimit⟩ := C.upper_bound (fun n => (seq n).val) (fun n => (round n).1)
  refine ⟨limit, hlimit 0, ?_⟩
  intro kind r
  obtain ⟨n, hn⟩ := C.exhaustive origin kind r
  exact C.persists ((round n).2 kind r hn) (hlimit (n+1))

/-- The two successor-stage conditions of Proposition 2.17.1. -/
structure Chain where
  stage : Nat → C.Stage
  start : stage 0 = C.initial
  extends_next : ∀ n, C.extendsStage (stage n) (stage (n+1))
  realizes : ∀ n kind r, C.solved (stage n) kind r (stage (n+1))

/-- Iterating saturation yields the outer ω-chain. Requests introduced at
any outer stage are realized at its immediate successor. -/
theorem chain_exists : Nonempty C.Chain := by
  classical
  let seq : Nat → C.Stage := Nat.rec C.initial (fun _ x => Classical.choose (C.saturate x))
  exact ⟨⟨seq, rfl, fun n => (Classical.choose_spec (C.saturate (seq n))).1,
    fun n => (Classical.choose_spec (C.saturate (seq n))).2⟩⟩

/-- The remaining representation input is the interpretation of the
completed model chain as Pierce labels and Boolean blocks. -/
def Interpretation : Prop := C.Chain → Nonempty (ModelInterpretation M)

theorem pierceData (interpret : C.Interpretation) : Nonempty (PierceData M.Carrier) := by
  obtain ⟨chain⟩ := C.chain_exists
  obtain ⟨model⟩ := interpret chain
  exact ⟨PierceData.ofRankedBlocks model.toRankedRepresentation⟩

end ModelConstruction
end FaithfulBorel.RigidKetonen

/-! ## Splitting and matrix refinement in a model stage -/

namespace FaithfulBorel.RigidKetonen

open DecompositionProfiles (total)

/-- A system of model stages over the input special monoid. Each value
records the finite tuples permitted at an element by that stage's model.
The first trace takes values modulo finite changes, as in TΨ. -/
structure ModelStages (S : CountableMonoid) where
  Stage : Type
  space : Stage → CountableMonoid
  special : ∀ i, SpecialGenerated (space i).Carrier
  initial : Stage
  base : ∀ i, PureEmbedding S.Carrier (space i).Carrier
  initial_onto : ∀ y : (space initial).Carrier, ∃ x, (base initial).toFun x = y
  firstTrace : ∀ i, (space i).Carrier → DoubleTrace.Germ
  firstTrace_zero : ∀ i, firstTrace i 0 = DoubleTrace.germ .identity
  permitted : ∀ i, (space i).Carrier → List DoubleTrace.Germ → Prop
  singleton_mem : ∀ i e, permitted i e [firstTrace i e]
  singleton_trace : ∀ i e t, permitted i e [t] → firstTrace i e = t
  /-- The initial model is an expansion of the modified seed of the manuscript. -/
  seed_mem : ∀ (x : S.Carrier) word, InitialSubmodel.Value x word →
    permitted initial ((base initial).toFun x) word
  extendsStage : Stage → Stage → Prop
  refl : ∀ x, extendsStage x x
  trans : ∀ {x y z}, extendsStage x y → extendsStage y z → extendsStage x z
  incl : ∀ {i j}, extendsStage i j → PureEmbedding (space i).Carrier (space j).Carrier
  incl_refl : ∀ i x, (incl (refl i)).toFun x = x
  incl_trans : ∀ {i j k} (h : extendsStage i j) (g : extendsStage j k) x,
    (incl (trans h g)).toFun x = (incl g).toFun ((incl h).toFun x)
  incl_base : ∀ {i j} (h : extendsStage i j) x, (incl h).toFun ((base i).toFun x) = (base j).toFun x
  trace_preserved : ∀ {i j} (h : extendsStage i j) x, firstTrace j ((incl h).toFun x) = firstTrace i x
  permitted_preserved : ∀ {i j} (h : extendsStage i j) {x word}, permitted i x word →
    permitted j ((incl h).toFun x) word

namespace ModelStages
variable {S : CountableMonoid} (A : ModelStages S)

theorem base_full (x : S.Carrier) (hx : x ≠ 0) :
    A.firstTrace A.initial ((A.base A.initial).toFun x) = DoubleTrace.germ .full :=
  (A.singleton_trace _ _ _ (A.seed_mem x _ (InitialSubmodel.single x))).trans
    (InitialSubmodel.trace_positive hx)

/-- The two explicit sets enumerated at one stage of the construction. -/
inductive Request (i : A.Stage) : RequirementKind → Type
  | split (e : (A.space i).Carrier) (word : List DoubleTrace.Germ)
      (nonempty : word ≠ []) (allowed : A.permitted i e word) : Request i .split
  | matrix (a b c d : (A.space i).Carrier) (equation : a+b=c+d) : Request i .matrix

/-- A solution consists of elements in the target stage, with their actual
sum and traces, or the four cells with their required row and column sums. -/
def Realized {i j} (h : A.extendsStage i j) {k} : A.Request i k → Prop
  | .split e word _ _ => ∃ pieces : List (A.space j).Carrier,
      total pieces = (A.incl h).toFun e ∧ pieces.map (A.firstTrace j) = word
  | .matrix a b c d _ => ∃ p q r s : (A.space j).Carrier,
      (A.incl h).toFun a = p+q ∧ (A.incl h).toFun b = r+s ∧
      (A.incl h).toFun c = p+r ∧ (A.incl h).toFun d = q+s

def move {i j} (h : A.extendsStage i j) {k} : A.Request i k → A.Request j k
  | .split e w ne ok => .split ((A.incl h).toFun e) w ne (A.permitted_preserved h ok)
  | .matrix a b c d eq => .matrix ((A.incl h).toFun a) ((A.incl h).toFun b)
      ((A.incl h).toFun c) ((A.incl h).toFun d)
      (((A.incl h).map_add a b).symm.trans
        ((congrArg (A.incl h).toFun eq).trans ((A.incl h).map_add c d)))

private theorem map_total {U V : CountableMonoid} (f : PureEmbedding U.Carrier V.Carrier)
    (xs : List U.Carrier) : total (xs.map f.toFun) = f.toFun (total xs) := by
  induction xs with
  | nil => exact f.map_zero.symm
  | cons x xs ih =>
    change f.toFun x + total (xs.map f.toFun) = f.toFun (x + total xs)
    rw [ih, f.map_add]

private theorem map_traces {i j} (g : A.extendsStage i j) (xs : List (A.space i).Carrier) :
    (xs.map (A.incl g).toFun).map (A.firstTrace j) = xs.map (A.firstTrace i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, A.trace_preserved, ih]

/-- Extending the target sends each witness to its image. -/
theorem realized_persists {i j l} (h : A.extendsStage i j) (g : A.extendsStage j l)
    {k} (r : A.Request i k) (sol : A.Realized h r) : A.Realized (A.trans h g) r := by
  cases r with
  | split e w ne ok =>
    obtain ⟨xs, sum, traces⟩ := sol
    refine ⟨xs.map (A.incl g).toFun, ?_, (A.map_traces g xs).trans traces⟩
    exact (map_total (A.incl g) xs).trans
      ((congrArg (A.incl g).toFun sum).trans (A.incl_trans h g e).symm)
  | matrix a b c d equation =>
    obtain ⟨p,q,r,s,ha,hb,hc,hd⟩ := sol
    refine ⟨(A.incl g).toFun p, (A.incl g).toFun q, (A.incl g).toFun r, (A.incl g).toFun s, ?_⟩
    simp only [A.incl_trans h g, ha, hb, hc, hd, (A.incl g).map_add, and_self]

/-- Solving an old request in its transported form solves the original
request against the composite inclusion. -/
theorem realized_of_move {i j l} (h : A.extendsStage i j) (g : A.extendsStage j l)
    {k} (r : A.Request i k) (sol : A.Realized g (A.move h r)) : A.Realized (A.trans h g) r := by
  cases r <;> simpa only [Realized, move, A.incl_trans h g] using sol

/-- The remaining one-step facts are the enumerations, the two local
extension results of Lemma 2.20.1, and the limit-stage existence result. -/
structure ExpansionFacts : Prop where
  enumeration : ∀ i k, ∃ enum : Nat → Option (A.Request i k),
    ∀ r, ∃ n, enum n = some r
  one_step : ∀ i k (r : A.Request i k), ∃ j, ∃ h : A.extendsStage i j, A.Realized h r
  limit_stage : ∀ seq : Nat → A.Stage, (∀ n, A.extendsStage (seq n) (seq (n+1))) →
    ∃ j, ∀ n, A.extendsStage (seq n) j

noncomputable def toConstruction (F : A.ExpansionFacts) : ModelConstruction S where
  Stage := A.Stage
  initial := A.initial
  extendsStage := A.extendsStage
  refl := A.refl
  trans := A.trans
  Request := A.Request
  enumerate i k := Classical.choose (F.enumeration i k)
  exhaustive i k := Classical.choose_spec (F.enumeration i k)
  solved i _ r j := ∃ h : A.extendsStage i j, A.Realized h r
  persists := fun ⟨h, sol⟩ g => ⟨A.trans h g, A.realized_persists h g _ sol⟩
  extend_one := by
    intro i j h k r
    obtain ⟨l, g, sol⟩ := F.one_step j k (A.move h r)
    exact ⟨l, g, A.trans h g, A.realized_of_move h g r sol⟩
  upper_bound := F.limit_stage

end ModelStages
end FaithfulBorel.RigidKetonen

/-! ## The terminal chain of special monoids -/

namespace FaithfulBorel.RigidKetonen.ModelStages

open DecompositionProfiles

variable {S : CountableMonoid} (A : ModelStages S) {F : A.ExpansionFacts}
  (Q : (A.toConstruction F).Chain)

/-- The tower of the stage monoids in this particular saturated chain. -/
def chainTower : Tower where
  stage n := A.space (Q.stage n)
  step n := A.incl (Q.extends_next n)

noncomputable def chainLimit : (A.chainTower Q).Limit := (A.chainTower Q).directLimit

noncomputable def chainBase : PureEmbedding S.Carrier (A.chainLimit Q).space.Carrier :=
  ((A.chainLimit Q).incl 0).comp (A.base (Q.stage 0))

theorem terminalGenerated : SpecialGenerated (A.chainLimit Q).space.Carrier :=
  (A.chainLimit Q).specialGenerated (fun n => A.special (Q.stage n))

/-- Every binary equation at a stage has a matrix one stage later.
Exhaustiveness and injectivity of the inclusions then give binary
refinement on the whole direct limit. -/
theorem terminalRefinement : BinaryRefinement (A.chainLimit Q).space.Carrier := by
  apply (A.chainLimit Q).binaryRefinement
  intro n a b c d eq
  obtain ⟨_, witness⟩ := Q.realizes n .matrix (.matrix a b c d eq)
  exact witness

/-- Only the limit label map, additivity, and separation at special
elements remain to specify a profile model on this terminal monoid. -/
noncomputable def terminalProfile {W : Type} [Add W]
    (label : (A.chainLimit Q).space.Carrier → W)
    (add : ∀ a b, label (a+b) = label a + label b)
    (separates : SeparatesSpecial label) : ProfileModel (A.chainLimit Q).space.Carrier W :=
  { label, add, separates
    generated := A.terminalGenerated Q
    refinement := A.terminalRefinement Q }

end FaithfulBorel.RigidKetonen.ModelStages

/-! ## Transport of finite tuples and stage traces to the union -/

namespace FaithfulBorel.RigidKetonen

namespace Tower.Limit
variable {T : Tower} (L : T.Limit)

private theorem list_eventually (xs : List L.space.Carrier) :
    ∃ n, ∀ k ≥ n, ∃ ys : List (T.stage k).Carrier, ys.map (L.incl k).toFun = xs := by
  induction xs with
  | nil => exact ⟨0, fun _ _ => ⟨[], rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨m, hm⟩ := L.represented_late x
    obtain ⟨n, hn⟩ := ih
    refine ⟨max m n, ?_⟩
    intro k hk
    obtain ⟨y, hy⟩ := hm k (Nat.le_trans (Nat.le_max_left _ _) hk)
    obtain ⟨ys, hys⟩ := hn k (Nat.le_trans (Nat.le_max_right _ _) hk)
    exact ⟨y::ys, by simp only [List.map_cons, hy, hys]⟩

/-- Lift a finite tuple simultaneously beyond any prescribed stage. -/
theorem list_later (n : Nat) (xs : List L.space.Carrier) :
    ∃ k ≥ n, ∃ ys : List (T.stage k).Carrier, ys.map (L.incl k).toFun = xs := by
  obtain ⟨m, hm⟩ := L.list_eventually xs
  exact ⟨max n m, Nat.le_max_left _ _, hm _ (Nat.le_max_right _ _)⟩

end Tower.Limit

namespace ModelStages
variable {S : CountableMonoid} (A : ModelStages S) {F : A.ExpansionFacts}
  (Q : (A.toConstruction F).Chain)

theorem chainExt {n k : Nat} (h : n ≤ k) : A.extendsStage (Q.stage n) (Q.stage k) := by
  induction h with
  | refl => exact A.refl _
  | step _ ih => exact A.trans ih (Q.extends_next _)

/-- The stage-system maps agree with the inclusions in the terminal monoid. -/
theorem chainExt_commute {n k : Nat} (h : n ≤ k) (a : (A.space (Q.stage n)).Carrier) :
    ((A.chainLimit Q).incl k).toFun ((A.incl (A.chainExt Q h)).toFun a) =
      ((A.chainLimit Q).incl n).toFun a := by
  induction h with
  | refl =>
    change ((A.chainLimit Q).incl n).toFun ((A.incl (A.refl _)).toFun a) = _
    erw [A.incl_refl]
  | @step m h ih =>
    change ((A.chainLimit Q).incl (m+1)).toFun
      ((A.incl (A.trans (A.chainExt Q h) (Q.extends_next m))).toFun a) = _
    erw [A.incl_trans (A.chainExt Q h) (Q.extends_next m) a]
    exact ((A.chainLimit Q).commute m _).trans ih

private theorem firstTrace_agrees {n k : Nat} (a : (A.space (Q.stage n)).Carrier)
    (b : (A.space (Q.stage k)).Carrier)
    (h : ((A.chainLimit Q).incl n).toFun a = ((A.chainLimit Q).incl k).toFun b) :
    A.firstTrace (Q.stage n) a = A.firstTrace (Q.stage k) b := by
  let m := max n k
  let f := A.chainExt Q (show n ≤ m from Nat.le_max_left _ _)
  let g := A.chainExt Q (show k ≤ m from Nat.le_max_right _ _)
  have same : (A.incl f).toFun a = (A.incl g).toFun b := by
    apply ((A.chainLimit Q).incl m).injective
    exact (A.chainExt_commute Q (Nat.le_max_left n k) a).trans
      (h.trans (A.chainExt_commute Q (Nat.le_max_right n k) b).symm)
  exact (A.trace_preserved f a).symm.trans
    ((congrArg (A.firstTrace (Q.stage m)) same).trans (A.trace_preserved g b))

private theorem exists_trace (x : (A.chainLimit Q).space.Carrier) :
    ∃ t, ∃ n, ∃ a : (A.space (Q.stage n)).Carrier,
      ((A.chainLimit Q).incl n).toFun a = x ∧ A.firstTrace (Q.stage n) a = t := by
  obtain ⟨n, a, ha⟩ := (A.chainLimit Q).exhaustive x
  exact ⟨_, n, a, ha, rfl⟩

/-- Carry the first trace along inclusions to the terminal monoid. -/
noncomputable def terminalTrace (x : (A.chainLimit Q).space.Carrier) : DoubleTrace.Germ :=
  (A.exists_trace Q x).choose

theorem terminalTrace_incl (n : Nat) (a : (A.space (Q.stage n)).Carrier) :
    A.terminalTrace Q (((A.chainLimit Q).incl n).toFun a) = A.firstTrace (Q.stage n) a := by
  obtain ⟨k, b, hb, ht⟩ := (A.exists_trace Q (((A.chainLimit Q).incl n).toFun a)).choose_spec
  exact ht.symm.trans (A.firstTrace_agrees Q b a hb)

end ModelStages
end FaithfulBorel.RigidKetonen

/-! ## Identification of the terminal model -/

namespace FaithfulBorel.RigidKetonen

open DecompositionProfiles

/-- A set of allowed trace tuples with its unique one-entry trace. -/
structure MeasureValue where
  words : List DoubleTrace.Germ → Prop
  germ : DoubleTrace.Germ
  singleton_iff : ∀ a, words [a] ↔ a = germ

namespace MeasureValue

@[ext] theorem ext {u v : MeasureValue} (h : u.words = v.words) : u = v := by
  have hu := (u.singleton_iff u.germ).2 rfl
  rw [h] at hu
  have hg := (v.singleton_iff u.germ).1 hu
  cases u; cases v; cases h; cases hg; rfl

instance : Add MeasureValue where
  add u v := {
    words := profilePlus u.words v.words
    germ := u.germ + v.germ
    singleton_iff := by
      intro a
      constructor
      · rintro ⟨cols, left, right, mapped⟩
        cases cols with
        | nil => cases mapped
        | cons p ps =>
          cases ps with
          | nil =>
            have hl := (u.singleton_iff p.1).mp left
            have hr := (v.singleton_iff p.2).mp right
            simpa only [hl, hr] using (List.cons.inj mapped).1.symm
          | cons q qs => cases mapped
      · rintro rfl
        exact ⟨[(u.germ,v.germ)], (u.singleton_iff _).mpr rfl, (v.singleton_iff _).mpr rfl, rfl⟩ }

end MeasureValue

namespace ModelStages

variable {S : CountableMonoid} (A : ModelStages S)

/-- The old domain consists of coordinates occurring in tuples already
permitted at the stage (Definition 2.16.1). -/
def OldCoordinate (i : A.Stage) (t : DoubleTrace.Germ) : Prop :=
  ∃ e w, A.permitted i e w ∧ t ∈ w

/-- Properties of the actual model values that are needed to identify the
terminal model. Reflection uses exactly the old coordinate domain. -/
structure ValueLaws : Prop where
  trace_domain : ∀ i x, ∃ u : DoubleTrace.LevelZero, DoubleTrace.germ u.val = A.firstTrace i x
  trace_add : ∀ i a b, A.firstTrace i (a+b) = A.firstTrace i a + A.firstTrace i b
  permitted_nonempty : ∀ i e w, A.permitted i e w → w ≠ []
  decomposition_mem : ∀ i (pieces : List (A.space i).Carrier), pieces ≠ [] →
    A.permitted i (total pieces) (pieces.map (A.firstTrace i))
  reflect_old : ∀ {i j} (h : A.extendsStage i j) e word,
    (∀ t ∈ word, A.OldCoordinate i t) →
    A.permitted j ((A.incl h).toFun e) word → A.permitted i e word
  separate_special : ∀ i (e f : (A.space i).Carrier), SpecialSplit.IsSpecial e →
    A.permitted i e = A.permitted i f → e = f

private theorem total_map {U V : CountableMonoid} (f : PureEmbedding U.Carrier V.Carrier)
    (xs : List U.Carrier) : total (xs.map f.toFun) = f.toFun (total xs) := by
  induction xs with
  | nil => exact f.map_zero.symm
  | cons x xs ih =>
    change f.toFun x + total (xs.map f.toFun) = f.toFun (x + total xs)
    rw [ih, f.map_add]

private def measureOf {U : CountableMonoid} (τ : U.Carrier → DoubleTrace.Germ)
    (e : U.Carrier) : MeasureValue where
  words := decompositionProfile τ e
  germ := τ e
  singleton_iff a := by
    constructor
    · rintro ⟨pieces, ne, sum, traces⟩
      cases pieces with
      | nil => exact False.elim (ne rfl)
      | cons x xs =>
        cases xs with
        | nil =>
          have hx : x = e := (MonoidLaws.add_zero x).symm.trans sum
          exact (List.cons.inj traces).1.symm.trans (congrArg τ hx)
        | cons y ys => cases traces
    · rintro rfl
      exact ⟨[e], by simp, MonoidLaws.add_zero e, rfl⟩

variable {F : A.ExpansionFacts} (Q : (A.toConstruction F).Chain) (H : A.ValueLaws)

private theorem trace_of_list (n : Nat) (xs : List (A.space (Q.stage n)).Carrier) :
    (xs.map ((A.chainLimit Q).incl n).toFun).map (A.terminalTrace Q) =
      xs.map (A.firstTrace (Q.stage n)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (congrArg (fun z => z :: _) (A.terminalTrace_incl Q n x)).trans (congrArg (_ :: ·) ih)

include H

/-- Saturation turns every word permitted at a finite stage into a true
decomposition in the terminal monoid. -/
theorem permitted_to_limit (n : Nat) (e : (A.space (Q.stage n)).Carrier) (w : List DoubleTrace.Germ)
    (ok : A.permitted (Q.stage n) e w) :
    decompositionProfile (A.terminalTrace Q) (((A.chainLimit Q).incl n).toFun e) w := by
  obtain ⟨h, xs, sum, traces⟩ := Q.realizes n .split (.split e w (H.permitted_nonempty _ _ _ ok) ok)
  have ne : xs ≠ [] := by
    rintro rfl
    exact H.permitted_nonempty _ _ _ ok traces.symm
  let f := (A.chainLimit Q).incl (n+1)
  refine ⟨xs.map f.toFun, by intro h; exact ne (List.map_eq_nil_iff.mp h), ?_, (A.trace_of_list Q (n+1) xs).trans traces⟩
  exact (total_map f xs).trans ((congrArg f.toFun sum).trans ((A.chainLimit Q).commute n e))

/-- An old-domain word in a terminal decomposition was already permitted
at its original stage, by reflection in the definition of an expansion. -/
theorem limit_to_permitted (n : Nat) (e : (A.space (Q.stage n)).Carrier)
    (w : List DoubleTrace.Germ) (old : ∀ t ∈ w, A.OldCoordinate (Q.stage n) t)
    (ok : decompositionProfile (A.terminalTrace Q) (((A.chainLimit Q).incl n).toFun e) w) :
    A.permitted (Q.stage n) e w := by
  obtain ⟨xs, ne, sum, traces⟩ := ok
  obtain ⟨k, nk, ys, mapped⟩ := (A.chainLimit Q).list_later n xs
  have ne' : ys ≠ [] := by rintro rfl; exact ne mapped.symm
  let up := A.chainExt Q nk
  let f := (A.chainLimit Q).incl k
  have sum' : total ys = (A.incl up).toFun e := by
    apply f.injective
    exact (total_map f ys).symm.trans
      ((congrArg total mapped).trans (sum.trans (A.chainExt_commute Q nk e).symm))
  have words : ys.map (A.firstTrace (Q.stage k)) = w :=
    (A.trace_of_list Q k ys).symm.trans ((congrArg (List.map (A.terminalTrace Q)) mapped).trans traces)
  exact H.reflect_old up e w old (sum' ▸ words ▸ H.decomposition_mem (Q.stage k) ys ne')

/-- The old stage separates special elements. Its distinguishing word lives
in the old coordinate domain and remains distinguishing at the limit. -/
private theorem separates_stage (n : Nat) (a b : (A.space (Q.stage n)).Carrier)
    (sp : SpecialSplit.IsSpecial a)
    (eq : decompositionProfile (A.terminalTrace Q) (((A.chainLimit Q).incl n).toFun a) =
      decompositionProfile (A.terminalTrace Q) (((A.chainLimit Q).incl n).toFun b)) : a = b := by
  apply H.separate_special _ a b sp
  funext w
  apply propext
  constructor
  · intro ha
    have h := A.permitted_to_limit Q H n a w ha
    rw [eq] at h
    exact A.limit_to_permitted Q H n b w (fun t ht => ⟨a, w, ha, ht⟩) h
  · intro hb
    have h := A.permitted_to_limit Q H n b w hb
    rw [← eq] at h
    exact A.limit_to_permitted Q H n a w (fun t ht => ⟨b, w, hb, ht⟩) h

omit H in
private theorem reflect_special {U V : CountableMonoid} (f : PureEmbedding U.Carrier V.Carrier)
    {a : U.Carrier} (h : SpecialSplit.IsSpecial (f.toFun a)) : SpecialSplit.IsSpecial a := by
  intro b hb
  apply f.injective
  exact (h (f.toFun b) ((f.map_add _ _).symm.trans (congrArg f.toFun hb))).trans f.map_zero.symm

theorem terminalTrace_add (x y : (A.chainLimit Q).space.Carrier) :
    A.terminalTrace Q (x+y) = A.terminalTrace Q x + A.terminalTrace Q y := by
  obtain ⟨n, hx⟩ := (A.chainLimit Q).represented_late x
  obtain ⟨m, hy⟩ := (A.chainLimit Q).represented_late y
  let k := max n m
  obtain ⟨a, rfl⟩ := hx k (Nat.le_max_left _ _)
  obtain ⟨b, rfl⟩ := hy k (Nat.le_max_right _ _)
  erw [← ((A.chainLimit Q).incl k).map_add, A.terminalTrace_incl, A.terminalTrace_incl,
    A.terminalTrace_incl, H.trace_add]

/-- The terminal model value consists precisely of trace words of
decompositions. Additivity follows from the proved binary refinement;
special-element separation follows from old-domain reflection. -/
noncomputable def rawLimitProfile : ProfileModel (A.chainLimit Q).space.Carrier MeasureValue :=
  A.terminalProfile Q (measureOf (U := (A.chainLimit Q).space) (A.terminalTrace Q)) (by
    intro x y
    exact MeasureValue.ext (profile_add _ (A.terminalTrace_add Q H) (A.terminalRefinement Q) x y)) (by
    intro x y special eq
    obtain ⟨n, hx⟩ := (A.chainLimit Q).represented_late x
    obtain ⟨m, hy⟩ := (A.chainLimit Q).represented_late y
    let k := max n m
    obtain ⟨a, rfl⟩ := hx k (Nat.le_max_left _ _)
    obtain ⟨b, rfl⟩ := hy k (Nat.le_max_right _ _)
    exact congrArg _ (A.separates_stage Q H k a b (reflect_special _ special) (congrArg MeasureValue.words eq)))

/-- Restrict the lower projected monoid to values arising from this limit
model, so every projected label in a lifting square is a genuine value. -/
def RealizedValue := {v : MeasureValue // ∃ x, (A.rawLimitProfile Q H).label x = v}

instance : Add (A.RealizedValue Q H) where
  add u v := ⟨u.val + v.val, by
    obtain ⟨a, ha⟩ := u.property
    obtain ⟨b, hb⟩ := v.property
    exact ⟨a+b, ((A.rawLimitProfile Q H).add a b).trans (by rw [ha, hb])⟩⟩

noncomputable def limitProfile : ProfileModel (A.chainLimit Q).space.Carrier (A.RealizedValue Q H) :=
  A.terminalProfile Q (fun x => ⟨(A.rawLimitProfile Q H).label x, x, rfl⟩) (by
    intro a b
    exact Subtype.ext ((A.rawLimitProfile Q H).add a b)) (by
    intro x y sp eq
    exact (A.rawLimitProfile Q H).separates x y sp (congrArg Subtype.val eq))

theorem limit_germ_zero :
    ((A.limitProfile Q H).label 0).val.germ = DoubleTrace.germ .identity := by
  change A.terminalTrace Q 0 = _
  erw [← ((A.chainLimit Q).incl 0).map_zero, A.terminalTrace_incl, A.firstTrace_zero]

theorem limit_germ_positive (x : S.Carrier) (hx : x ≠ 0) :
    ((A.limitProfile Q H).label ((A.chainBase Q).toFun x)).val.germ = DoubleTrace.germ .full := by
  change A.terminalTrace Q (((A.chainLimit Q).incl 0).toFun ((A.base (Q.stage 0)).toFun x)) = _
  erw [A.terminalTrace_incl]
  have h : ∀ i, i = A.initial → A.firstTrace i ((A.base i).toFun x) = DoubleTrace.germ .full := by
    intro i hi
    subst i
    exact A.base_full x hx
  exact h _ Q.start

end ModelStages
end FaithfulBorel.RigidKetonen

/-! ## Construction inputs on the terminal model -/

namespace FaithfulBorel.RigidKetonen

open DecompositionProfiles

namespace ModelStages
variable {S : CountableMonoid} (A : ModelStages S) {F : A.ExpansionFacts}
  (Q : (A.toConstruction F).Chain) (H : A.ValueLaws)

/-- Partition and ranked-Boolean-block data on the model actually built at
the limit of the given chain. The projected labels and both the singleton
germ and the finite words of each model value are fixed here. -/
abbrev GeometryFor :=
  PartitionGeometry (A.chainLimit Q).space (A.limitProfile Q H)
    (fun v => v.val.germ) (fun v => v.val.words)

include H

private theorem terminal_domain (x : (A.chainLimit Q).space.Carrier) :
    ∃ u : DoubleTrace.LevelZero, DoubleTrace.germ u.val = A.terminalTrace Q x := by
  obtain ⟨n, y, rfl⟩ := (A.chainLimit Q).exhaustive x
  erw [A.terminalTrace_incl]
  exact H.trace_domain _ _

private theorem terminal_total (xs : List (A.chainLimit Q).space.Carrier) :
    DoubleTrace.germTotal (xs.map (A.terminalTrace Q)) = A.terminalTrace Q (total xs) := by
  induction xs with
  | nil => exact (A.limit_germ_zero Q H).symm
  | cons x xs ih =>
    change A.terminalTrace Q x + DoubleTrace.germTotal (xs.map (A.terminalTrace Q)) =
      A.terminalTrace Q (x + total xs)
    rw [ih, A.terminalTrace_add Q H]

/-- Every word in the terminal model consists of actual admissible germs
and has total equal to the distinguished singleton germ. -/
theorem word_domain (p : A.RealizedValue Q H) (qs) (hq : p.val.words qs) :
    qs ≠ [] ∧ DoubleTrace.germTotal qs = p.val.germ ∧
      ∀ q ∈ qs, ∃ u : DoubleTrace.LevelZero, DoubleTrace.germ u.val = q := by
  obtain ⟨v, x, hx⟩ := p
  subst v
  obtain ⟨xs, hn, ht, rfl⟩ := hq
  refine ⟨fun he => hn (List.map_eq_nil_iff.mp he), (A.terminal_total Q H xs).trans (congrArg _ ht), ?_⟩
  intro q hq
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq
  exact A.terminal_domain Q H y

noncomputable def interpretGeometry (G : A.GeometryFor Q H) : ModelInterpretation S where
  terminal := (A.chainLimit Q).space
  inclusion := A.chainBase Q
  WordLabel := A.RealizedValue Q H
  model := A.limitProfile Q H
  realization := {
    germOfLabel := fun v => v.val.germ
    germ_add := fun _ _ => rfl
    germ_zero := A.limit_germ_zero Q H
    germ_positive := A.limit_germ_positive Q H
    germWords := fun v => v.val.words
    germWords_ext := fun eq => Subtype.ext (MeasureValue.ext eq)
    germWords_one := fun p q => (p.val.singleton_iff q).trans eq_comm
    germWords_domain := A.word_domain Q H
    geometry := G }

end ModelStages

/-- Outstanding inputs in the general case. For a nontrivial special
monoid these are existence of model stages with the modified expansion
lemmas, and existence of the two sets of partition labels and ranked
Boolean blocks for the resulting terminal model. -/
def ConcretePierceConstruction : Prop :=
  ∀ S : CountableMonoid, SpecialGenerated S.Carrier → (∃ x : S.Carrier, x ≠ 0) →
    ∃ A : ModelStages S, ∃ F : A.ExpansionFacts, ∃ H : A.ValueLaws,
      ∀ Q : (A.toConstruction F).Chain, Nonempty (A.GeometryFor Q H)

theorem ConcretePierceConstruction.toConstruction (h : ConcretePierceConstruction)
    (S : CountableMonoid) (special : SpecialGenerated S.Carrier)
    (nontrivial : ∃ x : S.Carrier, x ≠ 0) : ∃ C : ModelConstruction S, C.Interpretation := by
  obtain ⟨A, F, H, geometry⟩ := h S special nontrivial
  refine ⟨A.toConstruction F, fun Q => ?_⟩
  obtain ⟨G⟩ := geometry Q
  exact ⟨A.interpretGeometry Q H G⟩

end FaithfulBorel.RigidKetonen

/-! ## Zero indices and the reduction interface -/

namespace FaithfulBorel.RigidKetonen

open KetonenInterface

private theorem eq_bot_of_trivial {A : Structure} (C : CountableBoolean A)
    (h : A.bot = A.top) (x : A.carrier) : x = A.bot :=
  C.bounds.anti _ _ (h.symm ▸ C.bounds.upper x) (C.bounds.lower x)

/-- Projection deletes a one-element Boolean factor, even when the other
factor is presented on an arbitrary carrier. -/
private theorem trivial_left {A : Structure} (C : CountableBoolean A)
    (h : A.bot = A.top) (D : Structure) : Isomorphic (Times A D) D := by
  refine ⟨{ toFun := Prod.snd, invFun := fun y => (A.bot, y),
            left := ?_, right := fun _ => rfl, le_iff := ?_, bot := rfl, top := rfl }⟩
  · intro x
    exact Prod.ext (eq_bot_of_trivial C h x.1).symm rfl
  · intro x y
    constructor
    · exact And.right
    · intro hxy
      exact ⟨(eq_bot_of_trivial C h x.1).symm ▸ C.bounds.lower y.1, hxy⟩

private theorem trivial_iso {A B : Structure} (CA : CountableBoolean A)
    (CB : CountableBoolean B) (ha : A.bot = A.top) (hb : B.bot = B.top) :
    Isomorphic A B := by
  refine ⟨{ toFun := fun _ => B.bot, invFun := fun _ => A.bot,
            left := fun x => (eq_bot_of_trivial CA ha x).symm,
            right := fun x => (eq_bot_of_trivial CB hb x).symm,
            le_iff := ?_, bot := rfl, top := hb }⟩
  intro x y
  exact iff_of_true ((eq_bot_of_trivial CA ha x).symm ▸ CA.bounds.lower y)
    (CB.refl _)

/-- Recover the stable remainder for every pair of indices. The only
construction input needed here is the positive-index factor theorem. -/
theorem factors_of_positive {M : Type} [Add M] [Zero M] [MonoidLaws M]
    (F : Family M) (positive : PositiveFactors F) : Factors F := by
  intro a b D hD h
  by_cases ha : a = 0
  · subst a
    have unitIso (X : Structure) := trivial_left (F.boolean 0) F.zero_trivial X
    have hDb : Isomorphic D (F.algebra b) := (h.trans (unitIso D)).symm
    refine ⟨b, MonoidLaws.zero_add b, ?_, ?_⟩
    · intro s _
      exact (hDb.prod (Isomorphic.refl (F.algebra s))).trans (F.product_iso b s)
    · intro _
      refine ⟨F.algebra 0, boolean_of_countable (F.boolean 0), ?_, fun s _ => unitIso _⟩
      exact ((prodComm D (F.algebra 0)).trans (unitIso D)).trans hDb
  have hb : b ≠ 0 := by
    intro hb
    subst b
    obtain ⟨e⟩ := h
    have hp := e.bot.symm.trans ((congrArg e.toFun F.zero_trivial).trans e.top)
    have hA : (F.algebra a).bot = (F.algebra a).top := congrArg Prod.fst hp
    exact ha (F.separates (trivial_iso (F.boolean a) (F.boolean 0) hA F.zero_trivial))
  obtain ⟨t, ht, absorbZero, complement⟩ := positive ha hb D hD h
  refine ⟨t, ht, ?_, complement⟩
  intro s hs
  by_cases hzero : t = 0
  · subst t
    rw [MonoidLaws.zero_add]
    exact absorbZero rfl s hs
  · obtain ⟨E, _, hDE, hEs⟩ := complement hzero
    exact ((Isomorphic.refl D).prod (hEs s hs).symm).trans
      ((prodAssoc D E (F.algebra s)).symm.trans
        ((hDE.prod (Isomorphic.refl (F.algebra s))).trans (F.product_iso t s)))

/-- Supply the precise fragment of the theorem consumed by the existing
formalization of the Borel reduction. -/
theorem toInterface (realization : Statement) : KetonenInterface.RigidKetonen := by
  intro M _ _ assoc comm leftZero rightZero conical countable
  letI : MonoidLaws M := ⟨assoc, comm, leftZero, rightZero, conical⟩
  obtain ⟨F, factors⟩ := realization M countable
  refine ⟨{ algebra := F.algebra, boolean := F.boolean, zero_trivial := F.zero_trivial,
            product_iso := fun a b => Classical.choice (F.product_iso a b),
            separates := fun e => F.separates ⟨e⟩, principal_remainder := ?_ }⟩
  intro a b _ _ p e
  let D := KetonenInterface.below (F.boolean b) p
  have hD : Boolean D := boolean_below (F.boolean b) p
  obtain ⟨t, ht, stable, _⟩ := factors D hD ⟨e⟩
  exact ⟨t, ht, stable⟩

end FaithfulBorel.RigidKetonen

/-! ## The rigid Ketonen theorem from the Pierce construction -/

namespace FaithfulBorel.RigidKetonen

private abbrev onePoint : Structure where
  carrier := Unit
  le _ _ := True
  bot := ()
  top := ()

private def onePointBoolean : KetonenInterface.CountableBoolean onePoint where
  code _ := 0
  inj := fun {_ _} _ => Subsingleton.elim _ _
  inf _ _ := ()
  sup _ _ := ()
  neg _ := ()
  bounds := ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ => trivial, fun _ => trivial⟩
  refl _ := trivial
  trans _ _ := trivial
  meet _ _ _ := iff_of_true trivial ⟨trivial, trivial⟩
  join _ _ _ := iff_of_true trivial ⟨trivial, trivial⟩
  meet_neg _ := rfl
  join_neg _ := rfl
  distribute _ _ _ := rfl

/-- If the monoid consists only of zero, every block is the singleton algebra. -/
theorem rigidKetonen_trivial {M : Type} [Add M] [Zero M] [MonoidLaws M]
    (all_zero : ∀ x : M, x = 0) : ∃ F : Family M, Factors F := by
  let F : Family M := {
    algebra := fun _ => onePoint
    boolean := fun _ => onePointBoolean
    zero_trivial := rfl
    product_iso := fun _ _ => ⟨{
      toFun := fun _ => ()
      invFun := fun _ => ((), ())
      left := fun p => by cases p with | mk a b => cases a; cases b; rfl
      right := fun x => by cases x; rfl
      le_iff := fun _ _ => iff_of_true ⟨trivial, trivial⟩ trivial
      bot := rfl
      top := rfl }⟩
    separates := fun {a b} _ => (all_zero a).trans (all_zero b).symm }
  exact ⟨F, factors_of_positive F (fun {a _} ha => False.elim (ha (all_zero a)))⟩

/-- Once the Pierce representation has been constructed, every conclusion
of the theorem holds for its restricted Boolean family. -/
theorem rigidKetonen_of_pierceData {M : Type} [Add M] [Zero M] [MonoidLaws M]
    (P : PierceData M) : Factors P.family :=
  factors_of_positive P.family P.positiveFactors

/-- The general implication has the full manuscript statement as its
conclusion. The construction input is explicit in its type. -/
theorem rigidKetonen_of_pierceConstruction (construct : ConcretePierceConstruction) : Statement := by
  intro M _ _ _ countable
  classical
  by_cases h : ∃ m : M, m ≠ 0
  · obtain ⟨m, hm⟩ := h
    obtain ⟨S, ⟨i⟩, hspecial⟩ := exists_special_extension countable
    obtain ⟨C, interpret⟩ := construct.toConstruction S hspecial ⟨i.toFun m, i.map_ne_zero hm⟩
    obtain ⟨P⟩ := C.pierceData interpret
    let restricted := P.restrict i
    exact ⟨restricted.family, rigidKetonen_of_pierceData restricted⟩
  · exact rigidKetonen_trivial (fun x => Classical.byContradiction (fun hx => h ⟨x, hx⟩))

/-- Pass the resulting realization to the existing graph-reduction code. -/
theorem reductionInterface_of_pierceConstruction (construct : ConcretePierceConstruction) :
    KetonenInterface.RigidKetonen :=
  toInterface (rigidKetonen_of_pierceConstruction construct)

end FaithfulBorel.RigidKetonen
end

/-! ## Source module PierceA -/
section
/-!
# Pierce's arguments for the rigid Ketonen representation

This file accompanies the RigidKetonen module. The Stone-space arguments
use finite Cantor–Bendixson stages and their intersection at ω, the range
of heights used by the rigid construction. The partition and submodel
arguments use the manuscript's double traces and eventual-equality germs.

The main theorem is `FaithfulBorel.RigidKetonen.rigidKetonen`. Its type
`Statement` in the companion module includes all direct-factor conclusions
of the manuscript. `FaithfulBorel.RigidKetonen.reductionInterface` supplies
the specialization consumed by the graph-reduction development.

Landmarks in the proof are `UniformClassification.isomorphic` (§1.10),
`Attach.uniform_realization` (§1.11), `LabelSystem.proposition_2_11_5`
(partition lifting), `StageUnion.saturated_seed` (modified Basic Lemma),
and `Saturated.label_recovered` (intrinsic recovery of measured labels).
The constructions are noncomputable and use classical choice.

Source: R. S. Pierce, "Countable Boolean algebras", Handbook of Boolean
Algebras, vol. 3, chapter 21; and the modified rigid construction in
faithfully-borel-complete.tex, theorem thm:rigid-ketonen.
-/

/-!
# Cantor–Bendixson invariants of clopen pieces

R. S. Pierce, *Countable Boolean algebras*, Chapter 21, §§1.4–1.9.
The height range here is 0 through ω, as required by the blocks in the
rigid Ketonen construction. `none` is ω. All sets and derivatives below
are sets of actual points. The predicate `Closed` uses a clopen basis.
-/

namespace FaithfulBorel.RigidKetonen.PierceStone

abbrev Region (X : Type) := X → Prop
def inter {X} (a b : Region X) : Region X := fun x => a x ∧ b x
def union {X} (a b : Region X) : Region X := fun x => a x ∨ b x
def compl {X} (a : Region X) : Region X := fun x => ¬ a x
def inside {X} (a b : Region X) : Prop := ∀ x, a x → b x
def joinRegions {X} (us : List (Region X)) : Region X := fun x => ∃ u ∈ us, u x

private theorem region_ext {X} {a b : Region X} (h : ∀ x, a x ↔ b x) : a=b :=
  funext fun x => propext (h x)

/-- Compact zero-dimensional Hausdorff spaces, using their algebra of
clopen sets as a basis. Compactness is the finite clopen subcover property. -/
structure Space where
  Point : Type
  clopen : Region Point → Prop
  whole : clopen (fun _ => True)
  compl_clopen : ∀ {u}, clopen u → clopen (compl u)
  inter_clopen : ∀ {u v}, clopen u → clopen v → clopen (inter u v)
  separates : ∀ {x y : Point}, x ≠ y → ∃ u, clopen u ∧ u x ∧ ¬ u y
  compact : ∀ (cover : Region Point → Prop), (∀ u, cover u → clopen u) →
    (∀ x, ∃ u, cover u ∧ u x) →
    ∃ us : List (Region Point), (∀ u ∈ us, cover u) ∧ ∀ x, joinRegions us x

namespace Space
variable (S : Space)

def Closed (a : Region S.Point) : Prop :=
  ∀ x, ¬a x → ∃ u, S.clopen u ∧ u x ∧ ∀ y, u y → ¬a y

theorem empty_clopen : S.clopen (fun _ => False) := by
  have h : compl (fun _ : S.Point => True) = (fun _ => False) := region_ext (fun _ => by simp [compl])
  exact h ▸ S.compl_clopen S.whole

theorem union_clopen {a b} (ha : S.clopen a) (hb : S.clopen b) : S.clopen (union a b) := by
  classical
  have h : compl (inter (compl a) (compl b)) = union a b := region_ext (fun x => by
    simp only [compl, inter, union]
    constructor
    · intro h
      by_cases ha : a x
      · exact Or.inl ha
      · exact Or.inr (Classical.byContradiction (fun hb => h ⟨ha,hb⟩))
    · exact fun h k => h.elim k.1 k.2)
  exact h ▸ S.compl_clopen (S.inter_clopen (S.compl_clopen ha) (S.compl_clopen hb))

theorem join_clopen {us : List (Region S.Point)} (h : ∀ u ∈ us, S.clopen u) :
    S.clopen (joinRegions us) := by
  induction us with
  | nil =>
    have he : joinRegions ([] : List (Region S.Point)) = fun _ => False :=
      region_ext (fun _ => by simp [joinRegions])
    rw [he]; exact S.empty_clopen
  | cons u us ih =>
    have he : joinRegions (u::us) = union u (joinRegions us) := region_ext (fun x => by
      simp [joinRegions, union])
    rw [he]
    exact S.union_clopen (h u (by simp)) (ih (fun v hv => h v (by simp [hv])))

theorem closed_clopen {u} (hu : S.clopen u) : S.Closed u :=
  fun _ hx => ⟨compl u, S.compl_clopen hu, hx, fun _ hy => hy⟩

theorem closed_inter {a b} (ha : S.Closed a) (hb : S.Closed b) : S.Closed (inter a b) := by
  intro x hx
  by_cases hax : a x
  · obtain ⟨u, hu, hux, h⟩ := hb x (fun h => hx ⟨hax,h⟩)
    exact ⟨u, hu, hux, fun y hy h' => h y hy h'.2⟩
  · obtain ⟨u, hu, hux, h⟩ := ha x hax
    exact ⟨u, hu, hux, fun y hy h' => h y hy h'.1⟩

theorem closed_union {a b} (ha : S.Closed a) (hb : S.Closed b) : S.Closed (union a b) := by
  intro x hx
  obtain ⟨u, hu, hux, h⟩ := ha x (fun h => hx (Or.inl h))
  obtain ⟨v, hv, hvx, g⟩ := hb x (fun h => hx (Or.inr h))
  exact ⟨inter u v, S.inter_clopen hu hv, ⟨hux,hvx⟩, fun y hy h' =>
    h'.elim (h y hy.1) (g y hy.2)⟩

/-- Every cover of a closed subset by basic clopens has a finite subcover. -/
theorem compact_closed {a} (ha : S.Closed a) (cover : Region S.Point → Prop)
    (cl : ∀ u, cover u → S.clopen u) (all : ∀ x, a x → ∃ u, cover u ∧ u x) :
    ∃ us : List (Region S.Point), (∀ u ∈ us, cover u) ∧ inside a (joinRegions us) := by
  classical
  let aux (u : Region S.Point) := cover u ∨ (S.clopen u ∧ ∀ y, u y → ¬a y)
  obtain ⟨us, hu, hall⟩ := S.compact aux (fun u h => h.elim (cl u) And.left) (by
    intro x
    by_cases hx : a x
    · obtain ⟨u, hc, hux⟩ := all x hx
      exact ⟨u, Or.inl hc, hux⟩
    · obtain ⟨u, hc, hux, h⟩ := ha x hx
      exact ⟨u, Or.inr ⟨hc,h⟩, hux⟩)
  refine ⟨us.filter (fun u => decide (cover u)), ?_, ?_⟩
  · intro u h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro x hx
    obtain ⟨u, hmem, hux⟩ := hall x
    have hcov : cover u := (hu u hmem).elim id (fun h => False.elim (h.2 x hux hx))
    exact ⟨u, List.mem_filter.mpr ⟨hmem, decide_eq_true hcov⟩, hux⟩

/-- Separation by a single clopen. This is the compactness step of 1.7.1. -/
theorem separate_closed {a b} (ha : S.Closed a) (hb : S.Closed b)
    (disjoint : ∀ x, a x → ¬ b x) :
    ∃ u, S.clopen u ∧ inside a u ∧ inside u (compl b) := by
  let C (u : Region S.Point) := S.clopen u ∧ inside u (compl b)
  obtain ⟨us, hus, cover⟩ := S.compact_closed ha C (fun _ => And.left) (by
    intro x hx
    obtain ⟨u, hu, hux, avoids⟩ := hb x (disjoint x hx)
    exact ⟨u, ⟨hu,avoids⟩, hux⟩)
  exact ⟨joinRegions us, S.join_clopen (fun u h => (hus u h).1), cover,
    fun x ⟨u, h, hux⟩ => (hus u h).2 x hux⟩

/-- Nonisolated points of a subspace. -/
def derivative (a : Region S.Point) : Region S.Point := fun x =>
  a x ∧ ∀ u, S.clopen u → u x → ∃ y, y ≠ x ∧ u y ∧ a y

theorem closed_derivative {a} (ha : S.Closed a) : S.Closed (S.derivative a) := by
  classical
  intro x hx
  by_cases hax : a x
  · have h : ¬ ∀ u, S.clopen u → u x → ∃ y, y ≠ x ∧ u y ∧ a y := fun h => hx ⟨hax,h⟩
    simp only [Classical.not_forall] at h
    obtain ⟨u, hu, hux, isolate⟩ := h
    refine ⟨u, hu, hux, ?_⟩
    intro y hy dy
    by_cases he : y = x
    · exact hx (he ▸ dy)
    · exact isolate ⟨y, he, hy, dy.1⟩
  · obtain ⟨u, hu, hux, h⟩ := ha x hax
    exact ⟨u, hu, hux, fun y hy d => h y hy d.1⟩

/-- A clopen cut commutes with the derivative (1.4.1). -/
theorem derivative_cut {u} (hu : S.clopen u) (a : Region S.Point) :
    S.derivative (inter u a) = inter u (S.derivative a) := by
  apply region_ext
  intro x
  constructor
  · intro h
    refine ⟨h.1.1, h.1.2, ?_⟩
    intro v hv hvx
    obtain ⟨y, ne, hyv, _, hay⟩ := h.2 v hv hvx
    exact ⟨y, ne, hyv, hay⟩
  · rintro ⟨hux, hax, lim⟩
    refine ⟨⟨hux,hax⟩, ?_⟩
    intro v hv hvx
    obtain ⟨y, ne, ⟨huy,hvy⟩, hay⟩ := lim (inter u v) (S.inter_clopen hu hv) ⟨hux,hvx⟩
    exact ⟨y, ne, hvy, huy, hay⟩

def layer : Nat → Region S.Point
  | 0 => fun _ => True
  | n+1 => S.derivative (layer n)

def kernel : Region S.Point := fun x => ∀ n, S.layer n x

/-- The hypothesis specifying the height range of the rigid blocks. -/
def StableAtOmega : Prop := S.derivative S.kernel = S.kernel

theorem layer_closed (n : Nat) : S.Closed (S.layer n) := by
  induction n with
  | zero => exact S.closed_clopen S.whole
  | succ n h => exact S.closed_derivative h

theorem layer_mono {n m : Nat} (h : n ≤ m) : inside (S.layer m) (S.layer n) := by
  induction m with
  | zero => have : n = 0 := by omega
            subst n; exact fun _ hx => hx
  | succ m ih =>
    by_cases hm : n ≤ m
    · exact fun x hx => ih hm x hx.1
    · have : n = m+1 := by omega
      subst n; exact fun _ hx => hx

theorem kernel_closed : S.Closed S.kernel := by
  classical
  intro x hx
  change ¬ ∀ n, S.layer n x at hx
  obtain ⟨n, hn⟩ := Classical.not_forall.mp hx
  obtain ⟨u, hu, hux, h⟩ := S.layer_closed n x hn
  exact ⟨u, hu, hux, fun y hy hk => h y hy (hk n)⟩

/-- The portion of the n-th derivative lying outside the perfect kernel. -/
def residue (u : Region S.Point) (n : Nat) : Region S.Point :=
  fun x => u x ∧ S.layer n x ∧ ¬S.kernel x

def NuAt (u : Region S.Point) (n : Nat) : Prop :=
  ∀ x, u x → S.layer n x → S.kernel x

def LambdaAt (u : Region S.Point) (n : Nat) : Prop := S.Closed (S.residue u n)

theorem nu_mono {u n m} (h : S.NuAt u n) (hn : n ≤ m) : S.NuAt u m :=
  fun x hu hx => h x hu (S.layer_mono hn x hx)

theorem lambda_mono {u n m} (h : S.LambdaAt u n) (hn : n ≤ m) : S.LambdaAt u m := by
  have eqn : S.residue u m = inter (S.residue u n) (S.layer m) := region_ext (fun x =>
    ⟨fun ⟨hu, hm, hk⟩ => ⟨⟨hu, S.layer_mono hn x hm, hk⟩,hm⟩,
     fun ⟨⟨hu, _, hk⟩, hm⟩ => ⟨hu,hm,hk⟩⟩)
  change S.Closed (S.residue u m)
  rw [eqn]; exact S.closed_inter h (S.layer_closed m)

theorem lambda_of_nu {u n} (h : S.NuAt u n) : S.LambdaAt u n := by
  have he : S.residue u n = (fun _ => False) := region_ext (fun x =>
    ⟨fun ⟨hu,hl,hk⟩ => hk (h x hu hl), False.elim⟩)
  change S.Closed (S.residue u n)
  rw [he]; exact S.closed_clopen S.empty_clopen

end Space

namespace Height

private theorem least_exists (p : Nat → Prop) (h : ∃ k, p k) :
    ∃ k, p k ∧ ∀ n, p n → k ≤ n := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases smaller : ∃ n, n < k ∧ p n
    · obtain ⟨n, hn, hp⟩ := smaller
      exact ih n hn hp
    · exact ⟨k, hk, fun n hp => Nat.le_of_not_gt (fun hn => smaller ⟨n,hn,hp⟩)⟩

/-- Least finite stage satisfying a tail property; ω if there is none. -/
noncomputable def first (p : Nat → Prop) : Option Nat := by
  classical exact if h : ∃ n, p n then some (least_exists p h).choose else none

def AtMost : Option Nat → Nat → Prop
  | some n, k => n ≤ k
  | none, _ => False

theorem atMost_first {p : Nat → Prop} (tail : ∀ {n m}, p n → n ≤ m → p m) (k : Nat) :
    AtMost (first p) k ↔ p k := by
  classical
  by_cases h : ∃ n, p n
  · simp only [first, dite_eq_left h, AtMost]
    exact ⟨tail (least_exists p h).choose_spec.1, (least_exists p h).choose_spec.2 k⟩
  · simp only [first, dite_eq_right h, AtMost]
    exact ⟨False.elim, fun hp => h ⟨k,hp⟩⟩

theorem ext {a b : Option Nat} (h : ∀ k, AtMost a k ↔ AtMost b k) : a=b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some n => exact False.elim ((h n).mpr (Nat.le_refl _))
  | some m =>
    cases b with
    | none => exact False.elim ((h m).mp (Nat.le_refl _))
    | some n => exact congrArg some (Nat.le_antisymm ((h n).mpr (Nat.le_refl _)) ((h m).mp (Nat.le_refl _)))

theorem atMost_max (a b : Option Nat) (k) :
    AtMost (heightMax a b) k ↔ AtMost a k ∧ AtMost b k := by
  cases a <;> cases b <;> simp [heightMax, AtMost, Nat.max_le]

end Height

namespace Space
variable (S : Space)

noncomputable def nu (u : Region S.Point) := Height.first (S.NuAt u)
noncomputable def lambda (u : Region S.Point) := Height.first (S.LambdaAt u)

theorem nu_bound (u) (k) : Height.AtMost (S.nu u) k ↔ S.NuAt u k :=
  Height.atMost_first (S.nu_mono) k

theorem lambda_bound (u) (k) : Height.AtMost (S.lambda u) k ↔ S.LambdaAt u k :=
  Height.atMost_first (S.lambda_mono) k

/-- A finite stage reaches the kernel precisely when its derivative is
stationary. Consequently ν is Pierce's least stationary stage. -/
theorem nuAt_iff_stationary {u} (hu : S.clopen u) (n) :
    S.NuAt u n ↔ inter u (S.layer n) = inter u (S.layer (n+1)) := by
  constructor
  · intro h
    apply region_ext
    exact fun x => ⟨fun ⟨ux,hx⟩ => ⟨ux,h x ux hx _⟩, fun ⟨ux,hx⟩ => ⟨ux,hx.1⟩⟩
  · intro fixed x ux hx m
    have later (k : Nat) : inter u (S.layer (n+k)) = inter u (S.layer n) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        exact ((S.derivative_cut hu (S.layer (n+k))).symm.trans (congrArg S.derivative ih)).trans
          ((S.derivative_cut hu (S.layer n)).trans fixed.symm)
    by_cases hm : m ≤ n
    · exact S.layer_mono hm x hx
    · have e : n+(m-n) = m := by omega
      have he := later (m-n)
      rw [e] at he
      exact (show inter u (S.layer m) x from he.symm ▸ (show inter u (S.layer n) x from ⟨ux,hx⟩)).2

/-- Proposition 1.6.1(a) for a union of clopen components. -/
theorem nu_union (u v : Region S.Point) :
    S.nu (union u v) = heightMax (S.nu u) (S.nu v) := by
  apply Height.ext
  intro k
  rw [S.nu_bound, Height.atMost_max, S.nu_bound, S.nu_bound]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun ⟨a,b⟩ x h => h.elim (a x) (b x)⟩

theorem lambdaAt_cut {u} (hu : S.clopen u) {a n} (h : S.LambdaAt a n) :
    S.LambdaAt (inter a u) n := by
  have eqn : S.residue (inter a u) n = inter (S.residue a n) u := region_ext
    (fun x => ⟨fun ⟨⟨ha,hux⟩,hl,hk⟩ => ⟨⟨ha,hl,hk⟩,hux⟩,
               fun ⟨⟨ha,hl,hk⟩,hux⟩ => ⟨⟨ha,hux⟩,hl,hk⟩⟩)
  change S.Closed _
  rw [eqn]
  exact S.closed_inter h (S.closed_clopen hu)

/-- Proposition 1.6.1(b). The closedness of the residue on a clopen
union is equivalent to closedness on both components. -/
theorem lambda_union {u v} (hu : S.clopen u) (hv : S.clopen v) :
    S.lambda (union u v) = heightMax (S.lambda u) (S.lambda v) := by
  apply Height.ext
  intro k
  rw [S.lambda_bound, Height.atMost_max, S.lambda_bound, S.lambda_bound]
  constructor
  · intro h
    have a : inter (union u v) u = u := region_ext (fun _ => ⟨And.right, fun x => ⟨Or.inl x,x⟩⟩)
    have b : inter (union u v) v = v := region_ext (fun _ => ⟨And.right, fun x => ⟨Or.inr x,x⟩⟩)
    exact ⟨a ▸ S.lambdaAt_cut hu h, b ▸ S.lambdaAt_cut hv h⟩
  · rintro ⟨a,b⟩
    have eqn : S.residue (union u v) k = union (S.residue u k) (S.residue v k) := by
      apply region_ext
      intro x
      exact ⟨fun ⟨p,r,s⟩ => p.elim (fun h => Or.inl ⟨h,r,s⟩) (fun h => Or.inr ⟨h,r,s⟩),
        fun h => h.elim (fun ⟨p,r,s⟩ => ⟨Or.inl p,r,s⟩) (fun ⟨p,r,s⟩ => ⟨Or.inr p,r,s⟩)⟩
    change S.Closed _
    rw [eqn]; exact S.closed_union a b

/-- Compactness forces a clopen piece disjoint from the ω-kernel to
vanish at one finite derivative, as used in the rigid block construction. -/
theorem finite_if_scattered {v} (hv : S.clopen v) (h : ∀ x, v x → ¬ S.kernel x) :
    ∃ n, ∀ x, v x → ¬ S.layer n x := by
  classical
  let C (u : Region S.Point) := S.clopen u ∧ ∃ n, inside u (compl (S.layer n))
  obtain ⟨us, hus, covers⟩ := S.compact_closed (S.closed_clopen hv) C (fun _ => And.left) (by
    intro x hx
    obtain ⟨n, hn⟩ := Classical.not_forall.mp (h x hx)
    obtain ⟨u, cl, ux, avoid⟩ := S.layer_closed n x hn
    exact ⟨u, ⟨cl,n,avoid⟩,ux⟩)
  have common : ∃ n, ∀ u ∈ us, inside u (compl (S.layer n)) := by
    clear covers
    induction us with
    | nil => exact ⟨0, fun _ h => by simp at h⟩
    | cons u us ih =>
      obtain ⟨n, hn⟩ := (hus u (by simp)).2
      obtain ⟨m, hm⟩ := ih (fun z hz => hus z (by simp [hz]))
      refine ⟨max n m, ?_⟩
      intro z hz x hzx hl
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hn x hzx (S.layer_mono (Nat.le_max_left _ _) x hl)
      · exact hm z hz x hzx (S.layer_mono (Nat.le_max_right _ _) x hl)
  obtain ⟨n, hn⟩ := common
  exact ⟨n, fun x hx => by
    obtain ⟨u, hu, hux⟩ := covers x hx
    exact hn u hu x hux⟩

/-- The uniform/scattered decomposition of Theorem 1.8.1, in the range
ν ≤ ω. The scattered piece has finite height. The trivial piece is allowed. -/
theorem split_uniform {a} (ha : S.clopen a) :
    ∃ u v, S.clopen u ∧ S.clopen v ∧ (∀ x, u x → ¬v x) ∧ union u v = a ∧
      S.nu u = S.lambda u ∧ S.lambda u = S.lambda a ∧
      (∀ x, a x → S.kernel x → u x) ∧ ∃ n, ∀ x, v x → ¬S.layer n x := by
  classical
  by_cases h : ∃ n, S.LambdaAt a n
  · let l := (Height.least_exists _ h).choose
    have hl : S.LambdaAt a l := (Height.least_exists _ h).choose_spec.1
    have minl : ∀ k, S.LambdaAt a k → l ≤ k := (Height.least_exists _ h).choose_spec.2
    obtain ⟨c, hc, keep, exclude⟩ := S.separate_closed
      (S.closed_inter (S.closed_clopen ha) S.kernel_closed) hl
      (fun _ hax r => r.2.2 hax.2)
    let u := inter a c
    let v := inter a (compl c)
    have hu := S.inter_clopen ha hc
    have hv := S.inter_clopen ha (S.compl_clopen hc)
    have partition : union u v = a := region_ext (fun x =>
      ⟨fun h => h.elim And.left And.left, fun ax => by
        by_cases cx : c x
        · exact Or.inl ⟨ax,cx⟩
        · exact Or.inr ⟨ax,cx⟩⟩)
    have vn : ∀ x, v x → ¬S.kernel x := fun x hx hk => hx.2 (keep x ⟨hx.1,hk⟩)
    have closedV (n : Nat) : S.LambdaAt v n := by
      have eqn : S.residue v n = inter v (S.layer n) := region_ext (fun x =>
        ⟨fun ⟨hv,hl,_⟩ => ⟨hv,hl⟩, fun ⟨hv,hl⟩ => ⟨hv,hl,vn x hv⟩⟩)
      change S.Closed _
      rw [eqn]; exact S.closed_inter (S.closed_clopen hv) (S.layer_closed n)
    have lamEq : S.lambda u = S.lambda a := by
      apply Height.ext
      intro k
      rw [← partition, S.lambda_union hu hv, Height.atMost_max]
      exact ⟨fun h => ⟨h,(S.lambda_bound v k).mpr (closedV k)⟩, And.left⟩
    have nuU : S.NuAt u l := by
      intro x ux lx
      exact Classical.byContradiction (fun nk => exclude x ux.2 ⟨ux.1,lx,nk⟩)
    have uniform : S.nu u = S.lambda u := by
      apply Height.ext
      intro k
      rw [S.nu_bound, S.lambda_bound]
      constructor
      · exact S.lambda_of_nu
      · intro h
        have h' := (S.lambda_bound u k).mpr h
        rw [lamEq] at h'
        exact S.nu_mono nuU (minl k ((S.lambda_bound a k).mp h'))
    exact ⟨u,v,hu,hv,fun _ ux vx => vx.2 ux.2,partition,uniform,lamEq,
      fun x ax hk => ⟨ax,keep x ⟨ax,hk⟩⟩,S.finite_if_scattered hv vn⟩
  · have uniform : S.nu a = S.lambda a := by
      apply Height.ext
      intro k
      rw [S.nu_bound, S.lambda_bound]
      exact ⟨S.lambda_of_nu, fun p => False.elim (h ⟨k,p⟩)⟩
    exact ⟨a, fun _ => False, ha, S.empty_clopen, fun _ _ hv => hv,
      region_ext (fun _ => ⟨fun h => h.elim id False.elim, Or.inl⟩), uniform, rfl, fun _ ax _ => ax,
      0, fun _ hv => hv.elim⟩

/-- A clopen neighbourhood of p misses the n-th scattered residue. -/
def Away (u : Region S.Point) (n : Nat) (p : S.Point) : Prop :=
  ∃ c, S.clopen c ∧ c p ∧ inside c (compl (S.residue u n))

theorem away_mono {u n m p} (h : S.Away u n p) (hn : n ≤ m) : S.Away u m p := by
  obtain ⟨c, hc, cp, avoid⟩ := h
  exact ⟨c,hc,cp, fun y cy hy => avoid y cy ⟨hy.1,S.layer_mono hn y hy.2.1,hy.2.2⟩⟩

noncomputable def rank (u : Region S.Point) (p : S.Point) := Height.first (fun n => S.Away u n p)

theorem rank_bound (u n p) : Height.AtMost (S.rank u p) n ↔ S.Away u n p :=
  Height.atMost_first S.away_mono n

/-- 1.9.2: cutting by a clopen restricts the rank function. -/
theorem rank_cut {u} (hu : S.clopen u) (a) {p} (hup : u p) :
    S.rank (inter a u) p = S.rank a p := by
  apply Height.ext
  intro n
  rw [S.rank_bound, S.rank_bound]
  constructor
  · rintro ⟨c, hc, cp, avoid⟩
    exact ⟨inter c u, S.inter_clopen hc hu, ⟨cp,hup⟩,
      fun x ⟨cx,ux⟩ ⟨ax,lx,nk⟩ => avoid x cx ⟨⟨ax,ux⟩,lx,nk⟩⟩
  · rintro ⟨c,hc,cp,avoid⟩
    exact ⟨c,hc,cp, fun x cx hx => avoid x cx ⟨hx.1.1,hx.2⟩⟩

/-- 1.9.2: the height λ is the least upper bound of the ranks on the
kernel. The displayed equivalence tests all finite upper bounds. -/
theorem lambda_rank_bound {u} (hu : S.clopen u) (n) :
    Height.AtMost (S.lambda u) n ↔
      ∀ p, u p → S.kernel p → Height.AtMost (S.rank u p) n := by
  rw [S.lambda_bound]
  constructor
  · intro h p _ hk
    exact (S.rank_bound u n p).mpr (h p (fun hp => hp.2.2 hk))
  · intro h p outside
    by_cases up : u p
    · by_cases lp : S.layer n p
      · have kp : S.kernel p := Classical.byContradiction (fun neg => outside ⟨up,lp,neg⟩)
        exact (S.rank_bound _ _ _).mp (h p up kp)
      · obtain ⟨c,hc,cp,miss⟩ := S.layer_closed n p lp
        exact ⟨c,hc,cp,fun x cx hx => miss x cx hx.2.1⟩
    · exact ⟨compl u,S.compl_clopen hu,up,fun _ nx hx => nx hx.1⟩

/-- The strict finite superlevel sets of the kernel rank are closed.
The superlevel at ω is their intersection. -/
theorem rank_superlevel_closed {u} (hu : S.clopen u) (n) :
    S.Closed (fun x => u x ∧ S.kernel x ∧ ¬ Height.AtMost (S.rank u x) n) := by
  have outside : S.Closed (fun x => ¬ Height.AtMost (S.rank u x) n) := by
    classical
    intro x hx
    obtain ⟨c,hc,cx,miss⟩ := (S.rank_bound u n x).mp (Classical.byContradiction hx)
    exact ⟨c,hc,cx,fun y cy neg => neg ((S.rank_bound u n y).mpr ⟨c,hc,cy,miss⟩)⟩
  exact S.closed_inter (S.closed_clopen hu) (S.closed_inter S.kernel_closed outside)

end Space
end FaithfulBorel.RigidKetonen.PierceStone

/-!
# Stone representations and the Boolean splitting theorem

The order of clopens of a chart is the relative Boolean algebra on its
support. We reconstruct the homeomorphism induced by an order isomorphism
using compactness, and transport the actual derivative invariants along it.
-/

namespace FaithfulBorel.RigidKetonen.PierceStone

structure Chart where
  space : Space
  support : Region space.Point
  cl : space.clopen support

namespace Chart

variable (C : Chart)

abbrev Pt := {x : C.space.Point // C.support x}

structure Piece where
  region : Region C.space.Point
  cl : C.space.clopen region
  sub : inside region C.support

@[ext] theorem Piece.ext {C : Chart} {a b : C.Piece} (h : ∀ x, a.region x ↔ b.region x) : a = b := by
  cases a; cases b
  congr
  exact funext (fun _ => propext (h _))

def empty : C.Piece := ⟨fun _ => False,C.space.empty_clopen,fun _ => False.elim⟩
def full : C.Piece := ⟨C.support,C.cl,fun _ => id⟩

def meet (a b : C.Piece) : C.Piece :=
  ⟨inter a.region b.region,C.space.inter_clopen a.cl b.cl,fun x h => a.sub x h.1⟩
def join (a b : C.Piece) : C.Piece :=
  ⟨union a.region b.region,C.space.union_clopen a.cl b.cl,fun x h => h.elim (a.sub x) (b.sub x)⟩
def neg (a : C.Piece) : C.Piece :=
  ⟨inter C.support (compl a.region),C.space.inter_clopen C.cl (C.space.compl_clopen a.cl),
    fun _ => And.left⟩
def cut {u} (hu : C.space.clopen u) : C.Piece :=
  ⟨inter C.support u,C.space.inter_clopen C.cl hu,fun _ => And.left⟩

def algebra : Structure where
  carrier := C.Piece
  le a b := inside a.region b.region
  bot := C.empty
  top := C.full

def ops : BooleanOps C.algebra where
  inf := C.meet
  sup := C.join
  neg := C.neg
  bounds := ⟨fun _ _ h k => Piece.ext (fun x => ⟨h x,k x⟩),
    fun _ _ => False.elim,fun a => a.sub⟩
  refl _ _ := id
  trans f g x a := g x (f x a)
  meet _ _ _ := ⟨fun h => ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩,
    fun ⟨f,g⟩ x hx => ⟨f x hx,g x hx⟩⟩
  join _ _ _ := ⟨fun h => ⟨fun x hx => h x (Or.inl hx),fun x hx => h x (Or.inr hx)⟩,
    fun ⟨f,g⟩ x hx => hx.elim (f x) (g x)⟩
  meet_neg _ := Piece.ext (fun _ => ⟨fun h => h.2.2 h.1,False.elim⟩)
  join_neg a := Piece.ext (fun x => ⟨fun h => h.elim (a.sub x) And.left,fun hx => by
    by_cases ax : a.region x
    · exact Or.inl ax
    · exact Or.inr ⟨hx,ax⟩⟩)
  distribute _ _ _ := Piece.ext (fun _ => ⟨
    fun ⟨h,k⟩ => k.elim (fun l => Or.inl ⟨h,l⟩) (fun r => Or.inr ⟨h,r⟩),
    fun k => k.elim (fun ⟨h,l⟩ => ⟨h,Or.inl l⟩) (fun ⟨h,r⟩ => ⟨h,Or.inr r⟩)⟩)

def restrict (a : C.Piece) : Chart := ⟨C.space,a.region,a.cl⟩

/-- The clopen algebra of a partition is the genuine direct product of
the two relative clopen algebras. -/
def partitionIso (a b : C.Piece) (disj : ∀ x, a.region x → ¬ b.region x)
    (cover : ∀ x, C.support x → a.region x ∨ b.region x) :
    Collapse.Iso C.algebra (Times (C.restrict a).algebra (C.restrict b).algebra) where
  toFun u := (⟨inter u.region a.region,C.space.inter_clopen u.cl a.cl,fun _ => And.right⟩,
    ⟨inter u.region b.region,C.space.inter_clopen u.cl b.cl,fun _ => And.right⟩)
  invFun p := ⟨union p.1.region p.2.region,C.space.union_clopen p.1.cl p.2.cl,
    fun x h => h.elim (fun hx => a.sub x (p.1.sub x hx)) (fun hx => b.sub x (p.2.sub x hx))⟩
  left u := Piece.ext (fun x => ⟨fun h => h.elim And.left And.left,fun ux =>
    (cover x (u.sub x ux)).elim (fun ax => Or.inl ⟨ux,ax⟩) (fun bx => Or.inr ⟨ux,bx⟩)⟩)
  right p := by
    apply Prod.ext
    · exact Piece.ext (fun x => ⟨fun h => h.1.elim id (fun hb => False.elim (disj x h.2 (p.2.sub x hb))),
        fun h => ⟨Or.inl h,p.1.sub x h⟩⟩)
    · exact Piece.ext (fun x => ⟨fun h => h.1.elim (fun ha => False.elim (disj x (p.1.sub x ha) h.2)) id,
        fun h => ⟨Or.inr h,p.2.sub x h⟩⟩)
  le_iff u v := ⟨fun h => ⟨fun x hx => ⟨h x hx.1,hx.2⟩,fun x hx => ⟨h x hx.1,hx.2⟩⟩,
    fun ⟨f,g⟩ x hx => (cover x (u.sub x hx)).elim (fun ax => (f x ⟨hx,ax⟩).1) (fun bx => (g x ⟨hx,bx⟩).1)⟩
  bot := Prod.ext (Piece.ext (fun _ => ⟨And.left,False.elim⟩)) (Piece.ext (fun _ => ⟨And.left,False.elim⟩))
  top := Prod.ext (Piece.ext (fun x => ⟨And.right,fun h => ⟨a.sub x h,h⟩⟩))
    (Piece.ext (fun x => ⟨And.right,fun h => ⟨b.sub x h,h⟩⟩))

variable {C D : Chart}

private theorem image_meet (e : Collapse.Iso C.algebra D.algebra) (a b : C.Piece) :
    e.toFun (C.meet a b) = D.meet (e.toFun a) (e.toFun b) := by
  apply D.ops.bounds.anti
  · apply (D.ops.meet _ _ _).mpr
    exact ⟨(e.le_iff _ _).mp (fun _ => And.left),(e.le_iff _ _).mp (fun _ => And.right)⟩
  · let m := D.meet (e.toFun a) (e.toFun b)
    have leInv : C.algebra.le (e.invFun m) (C.meet a b) := by
      apply (C.ops.meet _ _ _).mpr
      constructor
      · apply (e.le_iff _ _).mpr; erw [e.right]; exact fun _ => And.left
      · apply (e.le_iff _ _).mpr; erw [e.right]; exact fun _ => And.right
    have mapped := (e.le_iff _ _).mp leInv
    erw [e.right] at mapped
    exact mapped

private theorem nonempty_image (e : Collapse.Iso C.algebra D.algebra) (a : C.Piece)
    (h : ∃ x, a.region x) : ∃ y, (e.toFun a).region y := by
  apply Classical.byContradiction
  intro empty
  have eqn : e.toFun a = e.toFun C.empty := by
    rw [show e.toFun C.empty = D.empty from e.bot]
    exact Piece.ext (fun y => ⟨fun hy => empty ⟨y,hy⟩, False.elim⟩)
  have eqp : a = C.empty := (e.left _).symm.trans ((congrArg e.invFun eqn).trans (e.left _))
  obtain ⟨x,hx⟩ := h
  rw [eqp] at hx
  exact hx

/-- The finite-intersection proof behind the point map in Stone duality.
A finite cover by clopens that miss the desired point would have images
whose complementary meet still contains the original point. -/
private theorem point_exists (e : Collapse.Iso C.algebra D.algebra) (x : C.Pt) :
    ∃ y : D.Pt, ∀ a : C.Piece, a.region x.val → (e.toFun a).region y.val := by
  classical
  apply Classical.byContradiction
  intro noPoint
  have none (y : D.Pt) : ∃ a : C.Piece, a.region x.val ∧ ¬(e.toFun a).region y.val := by
    have h : ¬ ∀ a : C.Piece, a.region x.val → (e.toFun a).region y.val :=
      fun h => noPoint ⟨y,h⟩
    obtain ⟨a,ha⟩ := Classical.not_forall.mp h
    exact ⟨a, not_imp.mp ha⟩
  let cover (u : Region D.space.Point) := ∃ a : C.Piece, a.region x.val ∧ u = (D.neg (e.toFun a)).region
  obtain ⟨us, valid, all⟩ := D.space.compact_closed (D.space.closed_clopen D.cl) cover
    (fun _ ⟨a,_,h⟩ => h ▸ (D.neg (e.toFun a)).cl) (by
      intro y hy
      obtain ⟨a,hax,hm⟩ := none ⟨y,hy⟩
      exact ⟨_,⟨a,hax,rfl⟩,hy,hm⟩)
  have combine : ∃ c : C.Piece, c.region x.val ∧
      ∀ u ∈ us, ∀ y, (e.toFun c).region y → ¬u y := by
    clear all
    induction us with
    | nil => exact ⟨C.full,x.property,fun _ h => by simp at h⟩
    | cons u us ih =>
      obtain ⟨c,hcx,avoids⟩ := ih (fun z hz => valid z (by simp [hz]))
      obtain ⟨a,hax,hea⟩ := valid u (by simp)
      refine ⟨C.meet a c,⟨hax,hcx⟩,?_⟩
      intro v hv y hy
      rw [image_meet] at hy
      rcases List.mem_cons.mp hv with rfl | mem
      · rw [hea]; exact fun h => h.2 hy.1
      · exact avoids v mem y hy.2
  obtain ⟨c,cx,miss⟩ := combine
  obtain ⟨y,cy⟩ := nonempty_image e c ⟨x.val,cx⟩
  obtain ⟨u,mem,uy⟩ := all y ((e.toFun c).sub y cy)
  exact miss u mem y cy uy

noncomputable def pointMap (e : Collapse.Iso C.algebra D.algebra) (x : C.Pt) : D.Pt :=
  (point_exists e x).choose

theorem pointMap_mem (e : Collapse.Iso C.algebra D.algebra) (x : C.Pt) (a : C.Piece) :
    (e.toFun a).region (pointMap e x).val ↔ a.region x.val := by
  have h := (point_exists e x).choose_spec
  refine ⟨?_,h a⟩
  intro ymem
  apply Classical.byContradiction
  intro miss
  have other := h (C.neg a) ⟨x.property,miss⟩
  have zero : C.meet a (C.neg a) = C.empty := C.ops.meet_neg _
  have contra : (D.meet (e.toFun a) (e.toFun (C.neg a))).region (pointMap e x).val := ⟨ymem,other⟩
  rw [← image_meet,zero,show e.toFun C.empty = D.empty from e.bot] at contra
  exact contra

private theorem same_point {x y : C.Pt}
    (h : ∀ a : C.Piece, a.region x.val ↔ a.region y.val) : x=y := by
  apply Subtype.ext
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,cl,ux,uy⟩ := C.space.separates ne
  exact uy (((h (C.cut cl)).mp ⟨x.property,ux⟩).2)

theorem point_left (e : Collapse.Iso C.algebra D.algebra) (x : C.Pt) :
    pointMap e.symm (pointMap e x) = x := by
  apply same_point
  intro a
  have h := pointMap_mem e.symm (pointMap e x) (e.toFun a)
  change (e.invFun (e.toFun a)).region _ ↔ _ at h
  erw [e.left] at h
  exact h.trans (pointMap_mem e x a)

theorem point_right (e : Collapse.Iso C.algebra D.algebra) (y : D.Pt) :
    pointMap e (pointMap e.symm y) = y := by
  apply same_point
  intro b
  have h := pointMap_mem e (pointMap e.symm y) (e.invFun b)
  erw [e.right] at h
  exact h.trans (pointMap_mem e.symm y b)

theorem layer_to (e : Collapse.Iso C.algebra D.algebra) (n : Nat) (x : C.Pt)
    (h : C.space.layer n x.val) : D.space.layer n (pointMap e x).val := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih x h.1, ?_⟩
    intro v hv vy
    let a := e.invFun (D.cut hv)
    have ea : e.toFun a = D.cut hv := e.right _
    have ax : a.region x.val := (pointMap_mem e x a).mp (ea.symm ▸ ⟨(pointMap e x).property,vy⟩)
    obtain ⟨z, ne, az, hz⟩ := h.2 a.region a.cl ax
    let z' : C.Pt := ⟨z,a.sub z az⟩
    refine ⟨(pointMap e z').val, ?_, ?_, ih z' hz⟩
    · intro eqn
      have eqp := congrArg (pointMap e.symm) (Subtype.ext eqn : pointMap e z' = pointMap e x)
      rw [point_left, point_left] at eqp
      exact ne (congrArg Subtype.val eqp)
    · have mem := (pointMap_mem e z' a).mpr az
      rw [ea] at mem
      exact mem.2

theorem layer_iff (e : Collapse.Iso C.algebra D.algebra) (n) (x : C.Pt) :
    C.space.layer n x.val ↔ D.space.layer n (pointMap e x).val := by
  refine ⟨layer_to e n x, fun h => ?_⟩
  simpa only [point_left] using layer_to e.symm n (pointMap e x) h

theorem kernel_iff (e : Collapse.Iso C.algebra D.algebra) (x : C.Pt) :
    C.space.kernel x.val ↔ D.space.kernel (pointMap e x).val :=
  ⟨fun h n => (layer_iff e n x).mp (h n), fun h n => (layer_iff e n x).mpr (h n)⟩

theorem away_to (e : Collapse.Iso C.algebra D.algebra) (n) (x : C.Pt)
    (h : C.space.Away C.support n x.val) : D.space.Away D.support n (pointMap e x).val := by
  obtain ⟨u,hu,ux,avoid⟩ := h
  let a := C.cut hu
  refine ⟨(e.toFun a).region,(e.toFun a).cl,(pointMap_mem e x a).mpr ⟨x.property,ux⟩,?_⟩
  intro z hz r
  let z' : D.Pt := ⟨z, r.1⟩
  let p := pointMap e.symm z'
  have ep : pointMap e p = z' := point_right e z'
  have ap := (pointMap_mem e p a).mp (ep.symm ▸ hz)
  have lp := layer_to e.symm n z' r.2.1
  have nk : ¬ C.space.kernel p.val := by
    intro k
    have kz := (kernel_iff e p).mp k
    rw [ep] at kz
    exact r.2.2 kz
  exact avoid p.val ap.2 ⟨p.property,lp,nk⟩

theorem rank_iso (e : Collapse.Iso C.algebra D.algebra) (x : C.Pt) :
    C.space.rank C.support x.val = D.space.rank D.support (pointMap e x).val := by
  apply Height.ext
  intro k
  rw [C.space.rank_bound, D.space.rank_bound]
  refine ⟨away_to e _ x, fun h => ?_⟩
  simpa only [point_left] using away_to e.symm _ (pointMap e x) h

private theorem nu_bound_to (e : Collapse.Iso C.algebra D.algebra) {k}
    (h : C.space.NuAt C.support k) : D.space.NuAt D.support k := by
  intro y sy ly
  let y' : D.Pt := ⟨y,sy⟩
  let x := pointMap e.symm y'
  have kx := h x.val x.property (layer_to e.symm k y' ly)
  exact (kernel_iff e.symm y').mpr kx

theorem nu_iso (e : Collapse.Iso C.algebra D.algebra) :
    C.space.nu C.support = D.space.nu D.support := by
  apply Height.ext
  intro k
  rw [C.space.nu_bound,D.space.nu_bound]
  exact ⟨nu_bound_to e,nu_bound_to e.symm⟩

theorem lambda_iso (e : Collapse.Iso C.algebra D.algebra) :
    C.space.lambda C.support = D.space.lambda D.support := by
  apply Height.ext
  intro k
  rw [C.space.lambda_rank_bound C.cl,D.space.lambda_rank_bound D.cl]
  constructor
  · intro h y sy ky
    let y' : D.Pt := ⟨y,sy⟩
    have eRank := rank_iso e.symm y'
    exact eRank.symm ▸ h _ (pointMap e.symm y').property ((kernel_iff e.symm y').mp ky)
  · intro h x sx kx
    let x' : C.Pt := ⟨x,sx⟩
    exact (rank_iso e x').symm ▸ h _ (pointMap e x').property ((kernel_iff e x').mp kx)

theorem boolean_split (C : Chart) : ∃ U V : Chart,
    Isomorphic C.algebra (Times U.algebra V.algebra) ∧
    U.space.nu U.support = U.space.lambda U.support ∧
    U.space.lambda U.support = C.space.lambda C.support ∧
    ∃ n, ∀ x, V.support x → ¬V.space.layer n x := by
  obtain ⟨u,v,hu,hv,disj,cover,uniform,lam,_,fin⟩ := C.space.split_uniform C.cl
  let a : C.Piece := ⟨u,hu,fun x ux => cover ▸ (Or.inl ux : union u v x)⟩
  let b : C.Piece := ⟨v,hv,fun x vx => cover ▸ (Or.inr vx : union u v x)⟩
  have all : ∀ x, C.support x → a.region x ∨ b.region x := by
    intro x hx
    change union u v x
    rw [cover]; exact hx
  exact ⟨C.restrict a,C.restrict b,⟨C.partitionIso a b disj all⟩,uniform,lam,fin⟩

end Chart
end FaithfulBorel.RigidKetonen.PierceStone

/-! # Lifting decompositions of derivatives

Pierce 1.7.1–1.7.3, p. 785. The statements here cover finite ξ and the
heights through ω used by the realization in Section 2 of the manuscript.
-/

namespace FaithfulBorel.RigidKetonen.PierceStone.Space

variable (S : Space)

theorem lift_partition {a} (ha : S.clopen a) {d u v : Region S.Point}
    (hu : S.Closed u) (hv : S.Closed v) (cover : ∀ x, a x ∧ d x ↔ u x ∨ v x)
    (disj : ∀ x, u x → ¬v x) :
    ∃ y z, S.clopen y ∧ S.clopen z ∧ union y z = a ∧
      (∀ x, y x → ¬ z x) ∧ inter y d = u ∧ inter z d = v := by
  obtain ⟨c,hc,keep,avoid⟩ := S.separate_closed hu hv disj
  refine ⟨inter a c,inter a (compl c),S.inter_clopen ha hc,S.inter_clopen ha (S.compl_clopen hc),
    ?_,fun _ hy hz => hz.2 hy.2,?_,?_⟩
  · apply funext; intro x; apply propext
    exact ⟨fun h => h.elim And.left And.left, fun ax => by
      by_cases cx : c x
      · exact Or.inl ⟨ax,cx⟩
      · exact Or.inr ⟨ax,cx⟩⟩
  · apply funext; intro x; apply propext
    exact ⟨fun ⟨⟨ax,cx⟩,dx⟩ => ((cover x).mp ⟨ax,dx⟩).resolve_right (avoid x cx),
      fun ux => by obtain ⟨ax,dx⟩ := (cover x).mpr (Or.inl ux); exact ⟨⟨ax,keep x ux⟩,dx⟩⟩
  · apply funext; intro x; apply propext
    exact ⟨fun ⟨⟨ax,nc⟩,dx⟩ => ((cover x).mp ⟨ax,dx⟩).resolve_left (fun ux => nc (keep x ux)),
      fun vx => by obtain ⟨ax,dx⟩ := (cover x).mpr (Or.inr vx); exact ⟨⟨ax,fun cx => avoid x cx vx⟩,dx⟩⟩

def IsolatedAt (a : Region S.Point) (n : Nat) (x : S.Point) : Prop :=
  a x ∧ S.layer n x ∧ ¬ S.layer (n+1) x

private theorem isolating {a n x} (h : S.IsolatedAt a n x) :
    ∃ u, S.clopen u ∧ u x ∧ ∀ y, u y → S.layer n y → y=x := by
  classical
  have bad : ¬ ∀ u, S.clopen u → u x → ∃ y, y≠x ∧ u y ∧ S.layer n y :=
    fun all => h.2.2 ⟨h.2.1,all⟩
  obtain ⟨u,hu⟩ := Classical.not_forall.mp bad
  obtain ⟨cl,h'⟩ := not_imp.mp hu
  obtain ⟨ux,nop⟩ := not_imp.mp h'
  exact ⟨u,cl,ux,fun y uy ly => Classical.byContradiction (fun ne => nop ⟨y,ne,uy,ly⟩)⟩

/-- Lift a specified finite list of isolated points of the n-th derivative.
The selected clopen has exactly these points at level n and no points at
level n+1. This is the finite selection in 1.7.2. -/
theorem cut_isolated {a} (ha : S.clopen a) {n} (xs : List S.Point)
    (h : ∀ x ∈ xs, S.IsolatedAt a n x) :
    ∃ u, S.clopen u ∧ inside u a ∧ (∀ x, u x ∧ S.layer n x ↔ x ∈ xs) ∧
      ∀ x, u x → ¬S.layer (n+1) x := by
  induction xs with
  | nil =>
    exact ⟨fun _ => False,S.empty_clopen,fun _ => False.elim,fun _ => by simp, fun _ h => h.elim⟩
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨v,cv,va,hit,vanish⟩ := ih (fun y m => h y (by simp [m]))
    obtain ⟨c,cc,cx,onlyX⟩ := S.isolating hx
    refine ⟨union (inter a c) v,S.union_clopen (S.inter_clopen ha cc) cv,
      fun y hy => hy.elim And.left (va y),?_,?_⟩
    · intro y
      constructor
      · rintro ⟨hy,ly⟩
        exact hy.elim (fun cy => List.mem_cons.mpr (Or.inl (onlyX y cy.2 ly)))
          (fun vy => List.mem_cons.mpr (Or.inr ((hit y).mp ⟨vy,ly⟩)))
      · intro mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨Or.inl ⟨hx.1,cx⟩,hx.2.1⟩
        · exact ⟨Or.inr ((hit y).mpr mem).1,((hit y).mpr mem).2⟩
    · intro y hy ly
      exact hy.elim (fun cy => hx.2.2 ((onlyX y cy.2 ly.1) ▸ ly)) (fun vy => vanish y vy ly)

private theorem avoid_finite (xs : List S.Point) (p : S.Point) (hp : p ∉ xs) :
    ∃ c, S.clopen c ∧ c p ∧ ∀ y ∈ xs, ¬ c y := by
  induction xs with
  | nil => exact ⟨_,S.whole,trivial,fun _ h => by simp at h⟩
  | cons x xs ih =>
    have ne : p≠x := fun eq => hp (List.mem_cons.mpr (Or.inl eq))
    obtain ⟨u,cu,up,nx⟩ := S.separates ne
    obtain ⟨v,cv,vp,miss⟩ := ih (fun mem => hp (List.mem_cons.mpr (Or.inr mem)))
    refine ⟨inter u v,S.inter_clopen cu cv,⟨up,vp⟩,?_⟩
    intro y hy ⟨uy,vy⟩
    exact (List.mem_cons.mp hy).elim (fun he => nx (he ▸ uy)) (fun m => miss y m vy)

private theorem closed_finite (xs : List S.Point) : S.Closed (fun x => x∈xs) := by
  intro x nx
  obtain ⟨c,hc,cx,h⟩ := S.avoid_finite xs x nx
  exact ⟨c,hc,cx,fun y cy m => h y m cy⟩

/-- If the nth layer loses only finitely many points inside a clopen, then
the next layer is stationary and the nth scattered residue is closed. -/
theorem bounds_of_finitely_many_isolated {a} (ha : S.clopen a) {n} (xs : List S.Point)
    (all : ∀ x, S.IsolatedAt a n x ↔ x ∈ xs) : S.NuAt a (n+1) ∧ S.LambdaAt a n := by
  classical
  have nu : S.NuAt a (n+1) := by
    apply (S.nuAt_iff_stationary ha _).mpr
    apply funext; intro x; apply propext
    refine ⟨?_,fun h => ⟨h.1,h.2.1⟩⟩
    rintro ⟨ax,lx⟩
    have notin : x ∉ xs := fun mem => ((all x).mpr mem).2.2 lx
    obtain ⟨c,cc,cx,miss⟩ := S.avoid_finite xs x notin
    refine ⟨ax,lx,?_⟩
    intro v cv vx
    obtain ⟨y,ne,⟨ay,cy,vy⟩,ly⟩ := lx.2 (inter a (inter c v))
      (S.inter_clopen ha (S.inter_clopen cc cv)) ⟨ax,cx,vx⟩
    exact ⟨y,ne,vy,Classical.byContradiction (fun lost => miss y ((all y).mp ⟨ay,ly,lost⟩) cy)⟩
  have e : S.residue a n = fun x => x ∈ xs := funext (fun x => propext
    ⟨fun r => (all x).mp ⟨r.1,r.2.1,fun lx => r.2.2 (nu x r.1 lx)⟩,
     fun mem => by obtain ⟨ax,lx,h⟩ := (all x).mpr mem; exact ⟨ax,lx,fun hk => h (hk _)⟩⟩)
  exact ⟨nu,by change S.Closed (S.residue a n); rw [e]; exact S.closed_finite xs⟩

/-- Corollary 1.7.3 at a finite level. A failure of either finite height
bound lets one split off any positive prescribed number of points of top
rank n. The witness gives the actual selected clopen and its top layer. -/
theorem extract_scattered {a} (ha : S.clopen a) (n m : Nat)
    (high : ¬ S.LambdaAt a n ∨ ¬ S.NuAt a (n+1)) :
    ∃ xs : List S.Point, xs.Nodup ∧ xs.length = m ∧
      ∃ u, S.clopen u ∧ inside u a ∧ (∀ x, u x ∧ S.layer n x ↔ x ∈ xs) ∧
        ∀ x, u x → ¬ S.layer (n+1) x := by
  classical
  have many : ∀ k, ∃ xs : List S.Point, xs.Nodup ∧ xs.length = k ∧ ∀ x ∈ xs, S.IsolatedAt a n x := by
    intro k
    induction k with
    | zero => exact ⟨[],by simp, rfl,fun _ h => by simp at h⟩
    | succ k ih =>
      obtain ⟨xs,nd,len,old⟩ := ih
      have fresh : ∃ p, S.IsolatedAt a n p ∧ p∉xs := by
        apply Classical.byContradiction; intro h
        have exhausted (p) : S.IsolatedAt a n p ↔ p∈xs :=
          ⟨fun hp => Classical.byContradiction (fun nmem => h ⟨p,hp,nmem⟩),old p⟩
        have both := S.bounds_of_finitely_many_isolated ha xs exhausted
        exact high.elim (fun low => low both.2) (fun low => low both.1)
      obtain ⟨p,hp,np⟩ := fresh
      exact ⟨p::xs,List.nodup_cons.mpr ⟨np,nd⟩,by simp [len],fun t ht =>
        (List.mem_cons.mp ht).elim (fun eq => eq.symm ▸ hp) (old t)⟩
  obtain ⟨xs,nd,len,h⟩ := many m
  exact ⟨xs,nd,len,S.cut_isolated ha xs h⟩

end FaithfulBorel.RigidKetonen.PierceStone.Space

/-! # Clopen charts for Boolean products and factors -/

namespace FaithfulBorel.RigidKetonen.PierceStone

private theorem liftList {I X : Type} (f : I → X) (xs : List X)
    (h : ∀ x ∈ xs, ∃ i, f i=x) : ∃ is : List I, is.map f=xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨i,rfl⟩ := h x (by simp)
    obtain ⟨is,his⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨i::is,by simp [his]⟩

theorem Space.compact_indexed (S : Space) {I : Type} (opens : I → Region S.Point)
    (cl : ∀ i, S.clopen (opens i)) (covers : ∀ x, ∃ i, opens i x) :
    ∃ is : List I, ∀ x, ∃ i ∈ is, opens i x := by
  let image (u : Region S.Point) := ∃ i, opens i=u
  obtain ⟨us, h, all⟩ := S.compact image (fun _ ⟨i, e⟩ => e ▸ cl i) (fun x => by
    obtain ⟨i,hi⟩ := covers x
    exact ⟨_,⟨i,rfl⟩,hi⟩)
  obtain ⟨is,rfl⟩ := liftList opens us h
  refine ⟨is,fun x => ?_⟩
  obtain ⟨u,hu,ux⟩ := all x
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  exact ⟨i,hi,ux⟩

theorem Space.compact_closed_indexed (S : Space) {a} (ha : S.Closed a) {I : Type}
    (opens : I → Region S.Point) (cl : ∀ i, S.clopen (opens i))
    (covers : ∀ x, a x → ∃ i, opens i x) :
    ∃ is : List I, ∀ x, a x → ∃ i ∈ is, opens i x := by
  let image (u : Region S.Point) := ∃ i, opens i=u
  obtain ⟨us, h, all⟩ := S.compact_closed ha image (fun _ ⟨i,e⟩ => e ▸ cl i)
    (fun x hx => by obtain ⟨i,hi⟩ := covers x hx; exact ⟨_,⟨i,rfl⟩,hi⟩)
  obtain ⟨is,rfl⟩ := liftList opens us h
  refine ⟨is,fun x hx => ?_⟩
  obtain ⟨u,hu,ux⟩ := all x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  exact ⟨i,hi,ux⟩

def Space.sum (S T : Space) : Space where
  Point := Sum S.Point T.Point
  clopen u := S.clopen (fun x => u (.inl x)) ∧ T.clopen (fun y => u (.inr y))
  whole := ⟨S.whole,T.whole⟩
  compl_clopen h := ⟨S.compl_clopen h.1,T.compl_clopen h.2⟩
  inter_clopen h k := ⟨S.inter_clopen h.1 k.1,T.inter_clopen h.2 k.2⟩
  separates := by
    intro x y ne
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        obtain ⟨u,cl,ux,uy⟩ := S.separates (fun e => ne (congrArg Sum.inl e))
        exact ⟨Sum.elim u (fun _ => False),⟨cl,T.empty_clopen⟩,ux,uy⟩
      | inr y => exact ⟨Sum.elim (fun _ => True) (fun _ => False),⟨S.whole,T.empty_clopen⟩,trivial,id⟩
    | inr x =>
      cases y with
      | inl y => exact ⟨Sum.elim (fun _ => False) (fun _ => True),⟨S.empty_clopen,T.whole⟩,trivial,id⟩
      | inr y =>
        obtain ⟨v,cl,vx,vy⟩ := T.separates (fun e => ne (congrArg Sum.inr e))
        exact ⟨Sum.elim (fun _ => False) v,⟨S.empty_clopen,cl⟩,vx,vy⟩
  compact cover cl all := by
    let I := {u : Region (Sum S.Point T.Point) // cover u}
    obtain ⟨ls, hl⟩ := S.compact_indexed (fun (i : I) x => i.val (.inl x))
      (fun i => (cl _ i.property).1) (fun x => by obtain ⟨u,hu,ux⟩ := all (.inl x); exact ⟨⟨u,hu⟩,ux⟩)
    obtain ⟨rs, hr⟩ := T.compact_indexed (fun (i : I) x => i.val (.inr x))
      (fun i => (cl _ i.property).2) (fun x => by obtain ⟨u,hu,ux⟩ := all (.inr x); exact ⟨⟨u,hu⟩,ux⟩)
    refine ⟨(ls++rs).map Subtype.val, ?_, ?_⟩
    · intro u hu
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      exact i.property
    · intro x
      cases x with
      | inl x =>
        obtain ⟨i,hi,ix⟩ := hl x
        exact ⟨_,List.mem_map.mpr ⟨i,List.mem_append.mpr (Or.inl hi),rfl⟩,ix⟩
      | inr x =>
        obtain ⟨i,hi,ix⟩ := hr x
        exact ⟨_,List.mem_map.mpr ⟨i,List.mem_append.mpr (Or.inr hi),rfl⟩,ix⟩

namespace Chart

def sum (C D : Chart) : Chart :=
  ⟨C.space.sum D.space,Sum.elim C.support D.support,⟨C.cl,D.cl⟩⟩

def sumIso (C D : Chart) : Collapse.Iso (C.sum D).algebra (Times C.algebra D.algebra) where
  toFun u := (⟨fun x => u.region (.inl x),u.cl.1,fun x hx => u.sub (.inl x) hx⟩,
    ⟨fun y => u.region (.inr y),u.cl.2,fun y hy => u.sub (.inr y) hy⟩)
  invFun p := ⟨Sum.elim p.1.region p.2.region,⟨p.1.cl,p.2.cl⟩,by
    intro x; cases x with | inl x => exact p.1.sub x | inr y => exact p.2.sub y⟩
  left _ := Piece.ext (fun x => by cases x <;> rfl)
  right _ := Prod.ext (Piece.ext (fun _ => Iff.rfl)) (Piece.ext (fun _ => Iff.rfl))
  le_iff u v := ⟨fun h => ⟨fun x => h (.inl x),fun y => h (.inr y)⟩,
    fun ⟨l,r⟩ x => by cases x with | inl x => exact l x | inr y => exact r y⟩
  bot := Prod.ext (Piece.ext (fun _ => Iff.rfl)) (Piece.ext (fun _ => Iff.rfl))
  top := Prod.ext (Piece.ext (fun _ => Iff.rfl)) (Piece.ext (fun _ => Iff.rfl))

private def swapIso (A B : Structure) : Collapse.Iso (Times A B) (Times B A) where
  toFun := Prod.swap
  invFun := Prod.swap
  left _ := rfl
  right _ := rfl
  le_iff _ _ := and_comm
  bot := rfl
  top := rfl

private theorem inject {X Y} (e : Collapse.Iso X Y) {a b} (h : e.toFun a=e.toFun b) :
    a=b := (e.left a).symm.trans ((congrArg e.invFun h).trans (e.left b))

private theorem prod_refl {X Y : Structure} {C : Chart}
    (e : Collapse.Iso (Times X Y) C.algebra) (z) : (Times X Y).le z z :=
  (e.le_iff _ _).mpr (C.ops.refl _)

private theorem prod_bounds {X Y : Structure} {C : Chart}
    (e : Collapse.Iso (Times X Y) C.algebra) : StrictPrincipal.Bounds (Times X Y) where
  anti a b h k := inject e (C.ops.bounds.anti _ _ ((e.le_iff _ _).mp h) ((e.le_iff _ _).mp k))
  lower a := (e.le_iff _ _).mpr (by rw [e.bot]; exact C.ops.bounds.lower _)
  upper a := (e.le_iff _ _).mpr (by rw [e.top]; exact C.ops.bounds.upper _)

private theorem left_bounds {X Y : Structure} {C : Chart}
    (e : Collapse.Iso (Times X Y) C.algebra) : StrictPrincipal.Bounds X where
  anti a b h k := congrArg Prod.fst ((prod_bounds e).anti (a,Y.bot) (b,Y.bot)
    ⟨h,(prod_refl e (a,Y.bot)).2⟩ ⟨k,(prod_refl e (a,Y.bot)).2⟩)
  lower a := ((prod_bounds e).lower (a,Y.bot)).1
  upper a := ((prod_bounds e).upper (a,Y.bot)).1

private def embedPiece (C : Chart) (u : C.Piece) (c : (C.restrict u).Piece) : C.Piece :=
  ⟨c.region,c.cl,fun x hx => u.sub x (c.sub x hx)⟩

/-- A factor of a represented Boolean product is the relative clopen
algebra at the image of the corresponding central element. -/
def firstFactor {X Y : Structure} {C : Chart} (e : Collapse.Iso (Times X Y) C.algebra) :
    Collapse.Iso X (C.restrict (e.toFun (X.top,Y.bot))).algebra := by
  let u := e.toFun (X.top,Y.bot)
  have boundsX := left_bounds e
  have boundsY := left_bounds ((swapIso Y X).trans e)
  have bb := (prod_refl e (X.bot,Y.bot)).2
  let f (a : X.carrier) : (C.restrict u).Piece :=
    ⟨(e.toFun (a,Y.bot)).region,(e.toFun (a,Y.bot)).cl,
      (e.le_iff _ _).mp ⟨boundsX.upper a,bb⟩⟩
  let g (c : (C.restrict u).Piece) : X.carrier := (e.invFun (embedPiece C u c)).1
  have back (c : (C.restrict u).Piece) : (g c,Y.bot) = e.invFun (embedPiece C u c) := by
    have h : (Times X Y).le (e.invFun (embedPiece C u c)) (X.top,Y.bot) := by
      apply (e.le_iff _ _).mpr
      erw [e.right]; exact c.sub
    exact Prod.ext rfl (boundsY.anti _ _ (boundsY.lower _) h.2)
  apply StrictPrincipal.fromOrder boundsX (C.restrict u).ops.bounds f g
  · intro a
    have eqn : embedPiece C u (f a) = e.toFun (a,Y.bot) := Piece.ext (fun _ => Iff.rfl)
    exact congrArg Prod.fst ((congrArg e.invFun eqn).trans (e.left _))
  · intro c
    apply Piece.ext
    intro x
    change (e.toFun (g c,Y.bot)).region x ↔ _
    erw [back c,e.right]; rfl
  · intro a b
    exact ⟨fun h => (e.le_iff _ _).mp ⟨h,bb⟩,fun h => ((e.le_iff _ _).mpr h).1⟩

theorem product_partition {X Y : Structure} {C : Chart} (e : Collapse.Iso (Times X Y) C.algebra) :
    ∃ a b : C.Piece, union a.region b.region = C.support ∧
      Isomorphic X (C.restrict a).algebra ∧ Isomorphic Y (C.restrict b).algebra := by
  let a := e.toFun (X.top,Y.bot)
  let b := e.toFun (X.bot,Y.top)
  let z := C.join a b
  have leA : (Times X Y).le (X.top,Y.bot) (e.invFun z) := by
    apply (e.le_iff _ _).mpr; erw [e.right]; exact fun _ => Or.inl
  have leB : (Times X Y).le (X.bot,Y.top) (e.invFun z) := by
    apply (e.le_iff _ _).mpr; erw [e.right]; exact fun _ => Or.inr
  have h := (e.le_iff (X.top,Y.top) (e.invFun z)).mp ⟨leA.1,leB.2⟩
  erw [e.right,show e.toFun (X.top,Y.top) = C.full from e.top] at h
  exact ⟨a,b,funext (fun x => propext ⟨z.sub x,h x⟩),
    ⟨firstFactor e⟩,⟨firstFactor ((swapIso Y X).trans e)⟩⟩

end Chart

/-- A point-space chart giving the bounded order of an actual Boolean algebra. -/
def HasChart (B : Structure) := ∃ C : Chart, Isomorphic B C.algebra

theorem HasChart.factors {X Y : Structure} (h : HasChart (Times X Y)) : HasChart X ∧ HasChart Y := by
  obtain ⟨C,⟨e⟩⟩ := h
  obtain ⟨a,b,_,l,r⟩ := Chart.product_partition e
  exact ⟨⟨C.restrict a,l⟩,⟨C.restrict b,r⟩⟩

theorem hasChart_clopenFactor {L : Type} {block : L → Structure} (charts : ∀ a, HasChart (block a))
    {B : Structure} (h : ClopenFactor block B) : HasChart B := by
  induction h with
  | whole a => exact charts a
  | congr _ iso ih =>
    obtain ⟨C,hC⟩ := ih
    exact ⟨C,iso.symm.trans hC⟩
  | prod _ _ l r =>
    obtain ⟨C,hC⟩ := l
    obtain ⟨D,hD⟩ := r
    exact ⟨C.sum D,(hC.prod hD).trans ⟨(C.sumIso D).symm⟩⟩
  | left _ ih => exact ih.factors.1
  | right _ ih => exact ih.factors.2

private noncomputable def invariant (f : Chart → Option Nat) (B : Structure) : Option Nat := by
  classical exact if h : HasChart B then f h.choose else some 0

private theorem invariant_of_iso (f : Chart → Option Nat)
    (invariant_iso : ∀ {C D : Chart}, Collapse.Iso C.algebra D.algebra → f C = f D)
    {B : Structure} {C : Chart} (h : Isomorphic B C.algebra) : invariant f B = f C := by
  classical
  have rep : HasChart B := ⟨C,h⟩
  simp only [invariant,dite_eq_left rep]
  obtain ⟨e⟩ := rep.choose_spec.symm.trans h
  exact invariant_iso e

noncomputable def nuOf := invariant (fun C => C.space.nu C.support)
noncomputable def lambdaOf := invariant (fun C => C.space.lambda C.support)

theorem nuOf_chart {B C} (h : Isomorphic B (Chart.algebra C)) : nuOf B = C.space.nu C.support :=
  invariant_of_iso _ Chart.nu_iso h
theorem lambdaOf_chart {B C} (h : Isomorphic B (Chart.algebra C)) : lambdaOf B = C.space.lambda C.support :=
  invariant_of_iso _ Chart.lambda_iso h

theorem heights_product {X Y : Structure} (h : HasChart (Times X Y)) :
    nuOf (Times X Y) = heightMax (nuOf X) (nuOf Y) ∧
    lambdaOf (Times X Y) = heightMax (lambdaOf X) (lambdaOf Y) := by
  obtain ⟨C,⟨e⟩⟩ := h
  obtain ⟨a,b,partition,hx,hy⟩ := Chart.product_partition e
  have iso : Isomorphic (Times X Y) C.algebra := ⟨e⟩
  rw [nuOf_chart iso,lambdaOf_chart iso,nuOf_chart hx,nuOf_chart hy,lambdaOf_chart hx,lambdaOf_chart hy]
  change C.space.nu C.support = heightMax (C.space.nu a.region) (C.space.nu b.region) ∧
    C.space.lambda C.support = heightMax (C.space.lambda a.region) (C.space.lambda b.region)
  rw [← partition]
  exact ⟨C.space.nu_union _ _,C.space.lambda_union a.cl b.cl⟩

def FiniteScattered (B : Structure) : Prop :=
  ∃ C : Chart, Isomorphic B C.algebra ∧ ∃ n, ∀ x, C.support x → ¬C.space.layer n x

theorem split_algebra {B : Structure} (h : HasChart B) :
    ∃ U V, nuOf U = lambdaOf U ∧ FiniteScattered V ∧ Isomorphic B (Times U V) := by
  obtain ⟨C, iso⟩ := h
  obtain ⟨U,V,prod,uniform,_,hv⟩ := Chart.boolean_split C
  have idU := Isomorphic.refl U.algebra
  exact ⟨U.algebra,V.algebra,(nuOf_chart idU).trans (uniform.trans (lambdaOf_chart idU).symm),
    ⟨V,Isomorphic.refl _,hv⟩,iso.trans prod⟩

end FaithfulBorel.RigidKetonen.PierceStone

namespace FaithfulBorel.RigidKetonen.PierceStone

/-- The characteristic of a nonempty finite-height scattered clopen: the
last nonempty derivative is at level n and its points are listed once. -/
structure TopLayer (S : Space) (a : Region S.Point) (n : Nat) (xs : List S.Point) : Prop where
  nodup : xs.Nodup
  nonempty : xs ≠ []
  points : ∀ x, a x ∧ S.layer n x ↔ x ∈ xs
  vanish : ∀ x, a x → ¬ S.layer (n+1) x

private theorem deduplicate {X : Type} (xs : List X) :
    ∃ ys : List X, ys.Nodup ∧ ∀ x, x∈ys ↔ x∈xs := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,clean,same⟩ := ih
    by_cases occurs : x∈ys
    · exact ⟨ys,clean,fun a => ⟨fun h => List.mem_cons.mpr (Or.inr ((same a).mp h)),
        fun h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ occurs) ((same a).mpr)⟩⟩
    · exact ⟨x::ys,List.nodup_cons.mpr ⟨occurs,clean⟩,fun a => by simp only [List.mem_cons,same]⟩

theorem topLayer_of_last {S : Space} {a} (ha : S.clopen a) {n}
    (live : ∃ x, a x ∧ S.layer n x) (stop : ∀ x, a x → ¬S.layer (n+1) x) :
    ∃ xs, TopLayer S a n xs := by
  classical
  let I := {x : S.Point // a x ∧ S.layer n x}
  have one (p : I) := S.cut_isolated ha (n := n) [p.val] (by
    intro x h
    have hp : x=p.val := by simpa using h
    subst x
    exact ⟨p.property.1,p.property.2,stop _ p.property.1⟩)
  let U (p : I) := (one p).choose
  have cert (p : I) := (one p).choose_spec
  obtain ⟨ps,cover⟩ := S.compact_closed_indexed (a := inter a (S.layer n))
    (S.closed_inter (S.closed_clopen ha) (S.layer_closed n)) U (fun p => (cert p).1) (by
      intro x hx
      let p : I := ⟨x,hx⟩
      exact ⟨p,(((cert p).2.2.1 x).mpr (by simp [p])).1⟩)
  obtain ⟨xs,clean,same⟩ := deduplicate (ps.map Subtype.val)
  have hit (x) : a x ∧ S.layer n x ↔ x∈xs := by
    rw [same]
    constructor
    · intro hx
      obtain ⟨p,hp,mem⟩ := cover x hx
      have he : x=p.val := by simpa using ((cert p).2.2.1 x).mp ⟨mem,hx.2⟩
      exact List.mem_map.mpr ⟨p,hp,he.symm⟩
    · intro m
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
      exact p.property
  obtain ⟨x,hx⟩ := live
  exact ⟨xs,clean,fun empty => by have p := (hit x).mp hx; simp [empty] at p,hit,stop⟩

theorem topLayer_exists {S : Space} {a} (ha : S.clopen a) (nonempty : ∃ x, a x) {k}
    (vanish : ∀ x, a x → ¬S.layer k x) : ∃ n, n<k ∧ ∃ xs, TopLayer S a n xs := by
  induction k with
  | zero =>
    obtain ⟨x,hx⟩ := nonempty
    exact False.elim (vanish x hx trivial)
  | succ k ih =>
    by_cases live : ∃ x, a x ∧ S.layer k x
    · exact ⟨k,Nat.lt_succ_self _,topLayer_of_last ha live vanish⟩
    · obtain ⟨n,hn,xs,h⟩ := ih (fun x ax lx => live ⟨x,ax,lx⟩)
      exact ⟨n,by omega,xs,h⟩

end FaithfulBorel.RigidKetonen.PierceStone

/-! Pierce, Handbook of Boolean Algebras III, chapter 21, pp. 778–779:
Definitions 1.1.2 and 1.2.1, and Vaught's Theorems 1.1.3 and 1.2.2.
A finite tree records matched clopen partitions. Refining each leaf
incorporates one new clopen. The union of the increasingly fine finite
matchings is used below to construct the Boolean isomorphism. -/

namespace FaithfulBorel.RigidKetonen.PierceStone.Vaught

structure Partition {C : Chart} (a l r : C.Piece) : Prop where
  cover : ∀ x, a.region x ↔ l.region x ∨ r.region x
  disjoint : ∀ x, l.region x → ¬r.region x

structure Relation (C D : Chart) where
  rel : C.Piece → D.Piece → Prop
  full : rel C.full D.full
  nonempty_iff : ∀ {a b}, rel a b → ((∃ x, a.region x) ↔ (∃ y, b.region y))
  split_left : ∀ {a b}, rel a b → ∀ l r, Partition a l r →
    ∃ l' r', Partition b l' r' ∧ rel l l' ∧ rel r r'
  split_right : ∀ {a b}, rel a b → ∀ l r, Partition b l r →
    ∃ l' r', Partition a l' r' ∧ rel l' l ∧ rel r' r

variable {C D : Chart}

def Relation.swap (R : Relation C D) : Relation D C where
  rel b a := R.rel a b
  full := R.full
  nonempty_iff h := (R.nonempty_iff h).symm
  split_left := R.split_right
  split_right := R.split_left

inductive Tree (rel : C.Piece → D.Piece → Prop) : C.Piece → D.Piece → Type where
  | leaf {a b} : rel a b → Tree rel a b
  | fork {a b a₀ a₁ b₀ b₁} : Partition a a₀ a₁ → Partition b b₀ b₁ →
    Tree rel a₀ b₀ → Tree rel a₁ b₁ → Tree rel a b

namespace Tree

variable {rel : C.Piece → D.Piece → Prop} {a : C.Piece} {b : D.Piece}

/-- Two points lie in corresponding leaves of this finite partition. -/
def matched {a : C.Piece} {b : D.Piece} (t : Tree rel a b) (x : C.space.Point) (y : D.space.Point) : Prop :=
  match t with
  | @leaf _ _ _ u v _ => u.region x ∧ v.region y
  | fork _ _ l r => l.matched x y ∨ r.matched x y

theorem bounds (t : Tree rel a b) {x y} (h : t.matched x y) : a.region x ∧ b.region y := by
  induction t with
  | leaf => exact h
  | fork p q _ _ ih jh =>
    rcases h with h|h
    · exact ⟨(p.cover x).mpr (.inl (ih h).1), (q.cover y).mpr (.inl (ih h).2)⟩
    · exact ⟨(p.cover x).mpr (.inr (jh h).1), (q.cover y).mpr (.inr (jh h).2)⟩

def flip {a : C.Piece} {b : D.Piece} (t : Tree rel a b) : Tree (fun v u => rel u v) b a :=
  match t with
  | leaf h => leaf h
  | fork p q l r => fork q p l.flip r.flip

theorem flip_matched (t : Tree rel a b) (x y) : t.flip.matched y x ↔ t.matched x y := by
  induction t with
  | leaf => exact and_comm
  | fork _ _ _ _ ih jh => exact or_congr ih jh

def Finer (s t : Tree rel a b) := ∀ x y, s.matched x y → t.matched x y
def Tracks (t : Tree rel a b) (u : C.Piece) (v : D.Piece) :=
  ∀ x y, t.matched x y → (u.region x ↔ v.region y)

theorem Tracks.mono {s t : Tree rel a b} (st : Finer s t) {u v} (h : t.Tracks u v) :
    s.Tracks u v := fun x y m => h x y (st x y m)

variable (R : Relation C D)

theorem represents_left (t : Tree R.rel a b) (x) (ax : a.region x) : ∃ y, t.matched x y := by
  induction t with
  | leaf h =>
    obtain ⟨y,hy⟩ := (R.nonempty_iff h).mp ⟨x,ax⟩
    exact ⟨y,ax,hy⟩
  | fork p _ _ _ ih jh =>
    rcases (p.cover x).mp ax with l | r
    · obtain ⟨y,hy⟩ := ih l
      exact ⟨y,Or.inl hy⟩
    · obtain ⟨y,hy⟩ := jh r
      exact ⟨y,Or.inr hy⟩

theorem represents_right (t : Tree R.rel a b) (y) (by' : b.region y) : ∃ x, t.matched x y := by
  obtain ⟨x,hx⟩ := represents_left R.swap t.flip y by'
  exact ⟨x,(t.flip_matched x y).mp hx⟩

private theorem cut_partition (a u : C.Piece) : Partition a (C.meet a u) (C.meet a (C.neg u)) where
  cover x := by
    constructor
    · intro ax
      by_cases hx : u.region x
      · exact .inl ⟨ax,hx⟩
      · exact .inr ⟨ax,a.sub _ ax,hx⟩
    · exact fun h => h.elim And.left And.left
  disjoint _ l r := r.2.2 l.2

/-- Split every left leaf along u; join its matching right pieces to get
one global image v. The disjoint sibling supports prevent interference. -/
theorem refine_left (t : Tree R.rel a b) (u : C.Piece) :
    ∃ (s : Tree R.rel a b) (v : D.Piece), inside v.region b.region ∧ Finer s t ∧ s.Tracks u v := by
  induction t with
  | @leaf a b h =>
    let p := cut_partition a u
    obtain ⟨b₀,b₁,q,h₀,h₁⟩ := R.split_left h _ _ p
    let s := fork p q (leaf h₀) (leaf h₁)
    refine ⟨s,b₀,fun y hy => (q.cover y).mpr (.inl hy),fun _ _ m => s.bounds m,?_⟩
    intro x y m
    rcases m with l | r
    · exact iff_of_true l.1.2 l.2
    · exact iff_of_false r.1.2.2 (fun h => q.disjoint y h r.2)
  | fork p q l r ih jh =>
    obtain ⟨l',v₀,sub₀,f₀,t₀⟩ := ih
    obtain ⟨r',v₁,sub₁,f₁,t₁⟩ := jh
    refine ⟨fork p q l' r',D.join v₀ v₁,?_,?_,?_⟩
    · intro y hy
      exact (q.cover y).mpr (hy.elim (fun h => .inl (sub₀ y h)) (fun h => .inr (sub₁ y h)))
    · intro x y h
      exact h.elim (fun z => .inl (f₀ x y z)) (fun z => .inr (f₁ x y z))
    · intro x y h
      rcases h with hl|hr
      · have impossible : ¬v₁.region y := fun k => q.disjoint y (l'.bounds hl).2 (sub₁ y k)
        exact (t₀ x y hl).trans ⟨Or.inl, fun k => k.elim id (fun z => (impossible z).elim)⟩
      · have impossible : ¬v₀.region y := fun k => q.disjoint y (sub₀ y k) (r'.bounds hr).2
        exact (t₁ x y hr).trans ⟨Or.inr, fun k => k.elim (fun z => (impossible z).elim) id⟩

theorem refine_right (t : Tree R.rel a b) (v : D.Piece) :
    ∃ (s : Tree R.rel a b) (u : C.Piece), Finer s t ∧ s.Tracks u v := by
  obtain ⟨s,u,_,st,h⟩ := refine_left R.swap t.flip v
  refine ⟨s.flip,u,fun x y m => (t.flip_matched x y).mp (st y x ((s.flip_matched y x).mp m)),?_⟩
  intro x y m
  exact (h y x ((s.flip_matched y x).mp m)).symm

end Tree

namespace Relation
variable (R : Relation C D)

abbrev State := Tree R.rel C.full D.full

private theorem round (t : R.State) (a : C.Piece) (b : D.Piece) :
    ∃ s : R.State, s.Finer t ∧ (∃ v, s.Tracks a v) ∧ (∃ u, s.Tracks u b) := by
  obtain ⟨mid,v,_,f,h⟩ := t.refine_left R a
  obtain ⟨s,u,g,k⟩ := mid.refine_right R b
  exact ⟨s,fun x y m => f x y (g x y m),⟨v,Tree.Tracks.mono g h⟩,⟨u,k⟩⟩

variable (left : Nat → C.Piece) (right : Nat → D.Piece)

private noncomputable def stage : Nat → R.State
  | 0 => .leaf R.full
  | n+1 => (R.round (stage n) (left n) (right n)).choose

private theorem step (n : Nat) :
    (R.stage left right (n+1)).Finer (R.stage left right n) ∧
      (∃ v, (R.stage left right (n+1)).Tracks (left n) v) ∧
      (∃ u, (R.stage left right (n+1)).Tracks u (right n)) :=
  (R.round (R.stage left right n) (left n) (right n)).choose_spec

private theorem later {n k : Nat} (nk : n ≤ k) : (R.stage left right k).Finer (R.stage left right n) := by
  induction nk with
  | refl => exact fun _ _ m => m
  | @step k _ ih => exact fun x y m => ih x y ((R.step left right k).1 x y m)

private def Graph (u : C.Piece) (v : D.Piece) := ∃ n, (R.stage left right n).Tracks u v

private theorem order_graph {u u' : C.Piece} {v v' : D.Piece}
    (h : R.Graph left right u v) (h' : R.Graph left right u' v') :
    inside u.region u'.region ↔ inside v.region v'.region := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  let k := max m n
  let t := R.stage left right k
  have hu : t.Tracks u v := Tree.Tracks.mono (R.later left right (Nat.le_max_left m n)) hm
  have hv : t.Tracks u' v' := Tree.Tracks.mono (R.later left right (Nat.le_max_right m n)) hn
  constructor
  · intro le y vy
    obtain ⟨x,hxy⟩ := t.represents_right R y (v.sub y vy)
    exact (hv x y hxy).mp (le x ((hu x y hxy).mpr vy))
  · intro le x ux
    obtain ⟨y,hxy⟩ := t.represents_left R x (u.sub x ux)
    exact (hv x y hxy).mpr (le y ((hu x y hxy).mp ux))

private theorem right_unique {a b c} (h : R.Graph left right a b) (k : R.Graph left right a c) :
    b=c := D.ops.bounds.anti _ _ ((R.order_graph left right h k).mp (C.ops.refl _))
      ((R.order_graph left right k h).mp (C.ops.refl _))

private theorem left_unique {a b c} (h : R.Graph left right a c) (k : R.Graph left right b c) :
    a=b := C.ops.bounds.anti _ _ ((R.order_graph left right h k).mpr (D.ops.refl _))
      ((R.order_graph left right k h).mpr (D.ops.refl _))

end Relation

/-- Vaught's back-and-forth isomorphism. Both countability assumptions
are for the clopen algebras of the two supports (finite algebras included). -/
theorem exists_iso_tracking (R : Relation C D) (countC : CountableIndex C.Piece)
    (countD : CountableIndex D.Piece) : ∃ e : Collapse.Iso C.algebra D.algebra,
    ∀ a : C.Piece, ∃ t : R.State, t.Tracks a (e.toFun a) := by
  classical
  obtain ⟨left,hleft⟩ := countC
  obtain ⟨right,hright⟩ := countD
  have total (a) : ∃ b, R.Graph left right a b := by
    obtain ⟨n,rfl⟩ := hleft a
    obtain ⟨b,hb⟩ := (R.step left right n).2.1
    exact ⟨b,n+1,hb⟩
  have onto (b) : ∃ a, R.Graph left right a b := by
    obtain ⟨n,rfl⟩ := hright b
    obtain ⟨a,ha⟩ := (R.step left right n).2.2
    exact ⟨a,n+1,ha⟩
  let f a := (total a).choose
  let g b := (onto b).choose
  have paired a : R.Graph left right a (f a) := (total a).choose_spec
  have reverse b : R.Graph left right (g b) b := (onto b).choose_spec
  have bottom : R.Graph left right C.empty D.empty := ⟨0,fun _ _ _ => Iff.rfl⟩
  have top : R.Graph left right C.full D.full :=
    ⟨0,fun _ _ h => iff_of_true h.1 h.2⟩
  exact ⟨{ toFun := f, invFun := g
           left := fun a => R.left_unique left right (reverse (f a)) (paired a)
           right := fun b => R.right_unique left right (paired (g b)) (reverse b)
           le_iff := fun a b => R.order_graph left right (paired a) (paired b)
           bot := R.right_unique left right (paired _) bottom
           top := R.right_unique left right (paired _) top },fun a => by
    obtain ⟨n,hn⟩ := paired a
    exact ⟨R.stage left right n,hn⟩⟩

theorem isomorphic (R : Relation C D) (countC : CountableIndex C.Piece)
    (countD : CountableIndex D.Piece) : Isomorphic C.algebra D.algebra := by
  obtain ⟨e,_⟩ := exists_iso_tracking R countC countD
  exact ⟨e⟩

/-- An injection of the clopen algebra into ℕ gives the needed enumeration.
Unused natural numbers enumerate the empty clopen. -/
theorem countable_of_presentation (C : Chart) (h : KetonenInterface.CountableBoolean C.algebra) :
    CountableIndex C.Piece := by
  classical
  let read (n : Nat) : C.Piece := if e : ∃ p : C.Piece, h.code p=n then e.choose else C.empty
  refine ⟨read,fun p => ⟨h.code p,?_⟩⟩
  have e : ∃ a : C.Piece, h.code a=h.code p := ⟨p,rfl⟩
  simp only [read,dite_eq_left e]
  exact h.inj e.choose_spec

end FaithfulBorel.RigidKetonen.PierceStone.Vaught

/-! The finite-height scattered case of Pierce 1.10.1. The matching
invariant of a nonempty scattered clopen is the index and finite size
of its last nonempty derivative. -/
namespace FaithfulBorel.RigidKetonen.PierceStone.FiniteScattered

open Vaught (Partition)
variable {C D : Chart}

def Vacant (a : C.Piece) := ∀ x, ¬a.region x

def Same (a : C.Piece) (b : D.Piece) : Prop :=
  (Vacant a ∧ Vacant b) ∨ ∃ n xs ys,
    TopLayer C.space a.region n xs ∧ TopLayer D.space b.region n ys ∧ xs.length=ys.length

private theorem nonempty_of_length {X Y : Type} {xs : List X} {ys : List Y} (h : xs ≠ [])
    (eq : xs.length=ys.length) : ys ≠ [] := by
  rintro rfl
  cases xs <;> simp_all

private theorem live {S : Space} {r n xs} (H : TopLayer S r n xs) : ∃ x, r x ∧ S.layer n x := by
  cases eq : xs with
  | nil => exact (H.nonempty eq).elim
  | cons x l => exact ⟨x,(H.points x).mpr (by simp [eq])⟩

theorem Same.symm {a : C.Piece} {b : D.Piece} : Same a b → Same b a
  | .inl ⟨x,y⟩ => .inl ⟨y,x⟩
  | .inr ⟨n,xs,ys,x,y,e⟩ => .inr ⟨n,ys,xs,y,x,e.symm⟩

private theorem inhabited_iff {a : C.Piece} {b : D.Piece} (h : Same a b) :
    (∃ x, a.region x) ↔ (∃ y, b.region y) := by
  rcases h with ⟨x,y⟩|⟨_,_,_,A,B,_⟩
  · exact iff_of_false (fun ⟨p,h⟩ => x p h) (fun ⟨p,h⟩ => y p h)
  · obtain ⟨p,hp,_⟩ := live A
    obtain ⟨q,hq,_⟩ := live B
    exact iff_of_true ⟨p,hp⟩ ⟨q,hq⟩

private theorem swapped {a l r : C.Piece} (P : Partition a l r) : Partition a r l :=
  ⟨fun x => (P.cover x).trans or_comm, fun x rx lx => P.disjoint x lx rx⟩

private theorem cut {b v : D.Piece} (vb : inside v.region b.region) :
    Partition b v (D.meet b (D.neg v)) where
  cover x := by
    constructor
    · intro bx
      by_cases vx : v.region x
      · exact .inl vx
      · exact .inr ⟨bx,b.sub x bx,vx⟩
    · exact fun h => h.elim (vb x) And.left
  disjoint _ vx rx := rx.2.2 vx

private theorem empty_left (b : D.Piece) : Partition b D.empty b :=
  ⟨fun _ => ⟨Or.inr,fun h => h.elim False.elim id⟩, fun _ h => h.elim⟩

private theorem remainder_top {a l r : C.Piece} {n xs} (A : TopLayer C.space a.region n xs)
    (P : Partition a l r) (miss : ∀ x, l.region x → ¬C.space.layer n x) :
    TopLayer C.space r.region n xs where
  nodup := A.nodup
  nonempty := A.nonempty
  vanish x h := A.vanish x ((P.cover x).mpr (.inr h))
  points x := by
    rw [← A.points]
    exact ⟨fun ⟨r,n⟩ => ⟨(P.cover x).mpr (.inr r),n⟩,
      fun ⟨a,n⟩ => ⟨((P.cover x).mp a).resolve_left (fun lx => miss x lx n),n⟩⟩

private theorem match_lower {a l r : C.Piece} {b : D.Piece} {n xs ys}
    (A : TopLayer C.space a.region n xs) (B : TopLayer D.space b.region n ys)
    (len : xs.length=ys.length) (P : Partition a l r)
    (miss : ∀ x, l.region x → ¬C.space.layer n x) :
    ∃ v w, Partition b v w ∧ Same l v ∧ Same r w := by
  have right := remainder_top A P miss
  by_cases inhabited : ∃ x, l.region x
  · obtain ⟨k,kn,ls,low⟩ := topLayer_exists l.cl inhabited miss
    have high : ¬D.space.NuAt b.region (k+1) := by
      obtain ⟨x,bx,lx⟩ := live B
      intro h
      exact B.vanish x bx (h x bx (D.space.layer_mono (by omega) x lx) (n+1))
    obtain ⟨vs,clean,count,v,cl,sub,hit,stop⟩ :=
      D.space.extract_scattered b.cl k ls.length (.inr high)
    let V : D.Piece := ⟨v,cl,fun x vx => b.sub x (sub x vx)⟩
    let Q := cut (b:=b) (v:=V) sub
    have right' := remainder_top B Q (fun x vx lx => stop x vx (D.space.layer_mono (by omega) x lx))
    exact ⟨_,_,Q,.inr ⟨k,ls,vs,low,⟨clean,nonempty_of_length low.nonempty count.symm,hit,stop⟩,
      count.symm⟩,.inr ⟨n,xs,ys,right,right',len⟩⟩
  · exact ⟨D.empty,b,empty_left b,.inl ⟨fun x h => inhabited ⟨x,h⟩,fun _ => id⟩,
      .inr ⟨n,xs,ys,right,B,len⟩⟩

private theorem filter_count {X : Type} (f : X → Bool) (xs : List X) :
    (xs.filter f).length + (xs.filter (fun x => !(f x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h] <;> omega

private theorem match_top {a l r : C.Piece} {b : D.Piece} {n xs ys}
    (A : TopLayer C.space a.region n xs) (B : TopLayer D.space b.region n ys)
    (len : xs.length=ys.length) (P : Partition a l r)
    (leftLive : ∃ x, l.region x ∧ C.space.layer n x)
    (rightLive : ∃ x, r.region x ∧ C.space.layer n x) :
    ∃ v w, Partition b v w ∧ Same l v ∧ Same r w := by
  classical
  let f (x) := decide (l.region x)
  let lx := xs.filter f
  let rx := xs.filter fun x => !(f x)
  have meml (x) : x∈lx ↔ x∈xs ∧ l.region x := by simp [lx,f]
  have memr (x) : x∈rx ↔ x∈xs ∧ ¬l.region x := by simp [rx,f]
  have split := filter_count f xs
  change lx.length+rx.length=xs.length at split
  have hitl (x) : l.region x ∧ C.space.layer n x ↔ x∈lx := by
    rw [meml,← A.points]
    exact ⟨fun ⟨l,n⟩ => ⟨⟨(P.cover x).mpr (.inl l),n⟩,l⟩,fun ⟨⟨_,n⟩,l⟩ => ⟨l,n⟩⟩
  have hitr (x) : r.region x ∧ C.space.layer n x ↔ x∈rx := by
    rw [memr,← A.points]
    exact ⟨fun ⟨r,n⟩ => ⟨⟨(P.cover x).mpr (.inr r),n⟩,fun l => P.disjoint x l r⟩,
      fun ⟨⟨a,n⟩,nl⟩ => ⟨((P.cover x).mp a).resolve_left nl,n⟩⟩
  have nonempty {X : Type} {zs : List X} {x : X} (m : x∈zs) : zs≠[] := by
    intro e; simp [e] at m
  obtain ⟨x,hx⟩ := leftLive
  obtain ⟨y,hy⟩ := rightLive
  have L : TopLayer C.space l.region n lx :=
    ⟨List.Pairwise.filter _ A.nodup,nonempty ((hitl x).mp hx),hitl,
      fun x h => A.vanish x ((P.cover x).mpr (.inl h))⟩
  have R : TopLayer C.space r.region n rx :=
    ⟨List.Pairwise.filter _ A.nodup,nonempty ((hitr y).mp hy),hitr,
      fun x h => A.vanish x ((P.cover x).mpr (.inr h))⟩
  let vs := ys.take lx.length
  let ws := ys.drop lx.length
  have glued : vs++ws=ys := List.take_append_drop _ _
  have clean : List.Pairwise (· ≠ ·) (vs++ws) := glued.symm ▸ B.nodup
  obtain ⟨vclean,wclean,disjoint⟩ := List.pairwise_append.mp clean
  have vlen : lx.length=vs.length := by dsimp [vs]; rw [List.length_take]; omega
  have wlen : rx.length=ws.length := by dsimp [ws]; rw [List.length_drop]; omega
  have mem (z) : z∈vs ∨ z∈ws ↔ z∈ys := by rw [← glued]; exact List.mem_append.symm
  have isolated (z) (zv : z∈vs) : D.space.IsolatedAt b.region n z := by
    obtain ⟨by',ly⟩ := (B.points z).mpr ((mem z).mp (.inl zv))
    exact ⟨by',ly,B.vanish z by'⟩
  obtain ⟨v,cl,sub,hit,stop⟩ := D.space.cut_isolated b.cl vs isolated
  let V : D.Piece := ⟨v,cl,fun x vx => b.sub x (sub x vx)⟩
  let W := D.meet b (D.neg V)
  have whit (z) : W.region z ∧ D.space.layer n z ↔ z∈ws := by
    constructor
    · rintro ⟨⟨bz,_,nv⟩,lz⟩
      exact ((mem z).mpr ((B.points z).mp ⟨bz,lz⟩)).resolve_left (fun vv => nv ((hit z).mpr vv).1)
    · intro zw
      obtain ⟨bz,lz⟩ := (B.points z).mpr ((mem z).mp (.inr zw))
      exact ⟨⟨bz,b.sub z bz,fun vz => disjoint z ((hit z).mp ⟨vz,lz⟩) z zw rfl⟩,lz⟩
  exact ⟨V,W,cut sub,.inr ⟨n,lx,vs,L,⟨vclean,nonempty_of_length L.nonempty vlen,hit,stop⟩,vlen⟩,
    .inr ⟨n,rx,ws,R,⟨wclean,nonempty_of_length R.nonempty wlen,whit,
      fun z h => B.vanish z h.1⟩,wlen⟩⟩

theorem match_partition {a l r : C.Piece} {b : D.Piece} (eq : Same a b) (P : Partition a l r) :
    ∃ v w, Partition b v w ∧ Same l v ∧ Same r w := by
  rcases eq with ⟨av,bv⟩|⟨n,xs,ys,A,B,len⟩
  · exact ⟨D.empty,b,empty_left b,.inl ⟨fun x h => av x ((P.cover x).mpr (.inl h)),fun _ => id⟩,
      .inl ⟨fun x h => av x ((P.cover x).mpr (.inr h)),bv⟩⟩
  · by_cases left : ∃ x, l.region x ∧ C.space.layer n x
    · by_cases right : ∃ x, r.region x ∧ C.space.layer n x
      · exact match_top A B len P left right
      · obtain ⟨v,w,Q,rv,lw⟩ := match_lower A B len (swapped P) (fun x h k => right ⟨x,h,k⟩)
        exact ⟨w,v,swapped Q,lw,rv⟩
    · exact match_lower A B len P (fun x h k => left ⟨x,h,k⟩)

theorem isomorphic_of_same (C D : Chart) (countC : CountableIndex C.Piece)
    (countD : CountableIndex D.Piece) (eq : Same C.full D.full) : Isomorphic C.algebra D.algebra := by
  apply Vaught.isomorphic (countC:=countC) (countD:=countD)
  exact { rel := Same, full := eq, nonempty_iff := inhabited_iff,
          split_left := fun h _ _ p => match_partition h p,
          split_right := by
            intro a b h l r p
            obtain ⟨v,w,q,lv,rw⟩ := match_partition h.symm p
            exact ⟨v,w,q,lv.symm,rw.symm⟩ }

/-- Countable Boolean algebras of clopens of finite-height scattered
spaces are isomorphic when their last derivative index and size agree. -/
theorem isomorphic_of_topLayer (C D : Chart) (countC : CountableIndex C.Piece)
    (countD : CountableIndex D.Piece) {n xs ys}
    (hC : TopLayer C.space C.support n xs) (hD : TopLayer D.space D.support n ys)
    (size : xs.length=ys.length) : Isomorphic C.algebra D.algebra :=
  isomorphic_of_same C D countC countD (.inr ⟨n,xs,ys,hC,hD,size⟩)

end FaithfulBorel.RigidKetonen.PierceStone.FiniteScattered

/-! Ranked kernel correspondence and transfer of partitions in Pierce §1.10.
The relative clopens of the closed kernel are restrictions of clopens of the
chart. Continuity in both directions is expressed on these relative clopens. -/
namespace FaithfulBorel.RigidKetonen.PierceStone

abbrev Chart.KernelPt (C : Chart) := {x : C.space.Point // C.support x ∧ C.space.kernel x}

structure KernelMap (C D : Chart) where
  toFun : C.KernelPt → D.KernelPt
  invFun : D.KernelPt → C.KernelPt
  left : ∀ x, invFun (toFun x) = x
  right : ∀ y, toFun (invFun y) = y
  image_clopen : ∀ a : C.Piece, ∃ b : D.Piece, ∀ x : C.KernelPt, a.region x.val ↔ b.region (toFun x).val
  preimage_clopen : ∀ b : D.Piece, ∃ a : C.Piece, ∀ y : D.KernelPt, b.region y.val ↔ a.region (invFun y).val
  rank_eq : ∀ x, C.space.rank C.support x.val = D.space.rank D.support (toFun x).val

namespace KernelMap
variable {C D : Chart} (K : KernelMap C D)

def Tracks (a : C.Piece) (b : D.Piece) : Prop :=
  ∀ x : C.KernelPt, a.region x.val ↔ b.region (K.toFun x).val

def symm : KernelMap D C where
  toFun := K.invFun
  invFun := K.toFun
  left := K.right
  right := K.left
  image_clopen := K.preimage_clopen
  preimage_clopen := K.image_clopen
  rank_eq y := by simpa only [K.right] using (K.rank_eq (K.invFun y)).symm

theorem tracks_symm {a : C.Piece} {b : D.Piece} : K.symm.Tracks b a ↔ K.Tracks a b := by
  constructor
  · intro h x
    simpa only [symm,K.left] using (h (K.toFun x)).symm
  · intro h y
    simpa only [symm,K.right] using (h (K.invFun y)).symm

theorem tracks_full : K.Tracks C.full D.full :=
  fun x => ⟨fun _ => (K.toFun x).property.1, fun _ => x.property.1⟩

theorem tracks_of_kernel_agreement {a a' : C.Piece} {b b' : D.Piece} (h : K.Tracks a b)
    (l : ∀ x : C.KernelPt, a'.region x.val ↔ a.region x.val)
    (r : ∀ y : D.KernelPt, b'.region y.val ↔ b.region y.val) : K.Tracks a' b' :=
  fun x => (l x).trans ((h x).trans (r (K.toFun x)).symm)

theorem piece_rank (a : C.Piece) {x} (hx : a.region x) :
    C.space.rank a.region x = C.space.rank C.support x := by
  have eqn : inter C.support a.region = a.region := funext (fun z => propext
    ⟨And.right,fun az => ⟨a.sub z az,az⟩⟩)
  rw [← eqn]
  exact C.space.rank_cut a.cl C.support hx

private theorem bound_to {a : C.Piece} {b : D.Piece} (h : K.Tracks a b) (n)
    (ha : Height.AtMost (C.space.lambda a.region) n) : Height.AtMost (D.space.lambda b.region) n := by
  apply (D.space.lambda_rank_bound b.cl n).mpr
  intro y hy ky
  let q : D.KernelPt := ⟨y,b.sub y hy,ky⟩
  let x := K.invFun q
  have e : K.toFun x = q := K.right q
  have bx : b.region (K.toFun x).val := e.symm ▸ hy
  have ax := (h x).mpr bx
  have t := (C.space.lambda_rank_bound a.cl n).mp ha x.val ax x.property.2
  rw [piece_rank a ax,K.rank_eq x,e] at t
  rw [piece_rank b hy]
  exact t

theorem lambda_eq {a : C.Piece} {b : D.Piece} (h : K.Tracks a b) :
    C.space.lambda a.region = D.space.lambda b.region :=
  Height.ext (fun n => ⟨K.bound_to h n,K.symm.bound_to (K.tracks_symm.mpr h) n⟩)

private theorem max_eq_side (a b : Option Nat) : a = heightMax a b ∨ b = heightMax a b := by
  cases a with
  | none => exact Or.inl rfl
  | some x =>
    cases b with
    | none => exact Or.inr rfl
    | some y =>
      by_cases h : x ≤ y
      · exact Or.inr (congrArg some (Nat.max_eq_right h).symm)
      · exact Or.inl (congrArg some (Nat.max_eq_left (Nat.le_of_not_ge h)).symm)

private theorem uniformize_small {a l r : D.Piece} (p : Vaught.Partition a l r)
    (ha : D.space.nu a.region = D.space.lambda a.region)
    (hl : D.space.lambda l.region = D.space.lambda a.region) :
    ∃ v w, Vaught.Partition a v w ∧
      (∀ x : D.KernelPt, l.region x.val ↔ v.region x.val) ∧
      (∀ x : D.KernelPt, r.region x.val ↔ w.region x.val) ∧
      D.space.nu v.region = D.space.lambda v.region ∧ D.space.nu w.region = D.space.lambda w.region := by
  obtain ⟨u,s,cu,cs,dis,us,unif,_,keep,n,vanish⟩ := D.space.split_uniform r.cl
  have cov (x) : u x ∨ s x ↔ r.region x := Iff.of_eq (congrFun us x)
  let w : D.Piece := ⟨u,cu,fun x hx => r.sub x ((cov x).mp (.inl hx))⟩
  let z : D.Piece := ⟨s,cs,fun x hx => r.sub x ((cov x).mp (.inr hx))⟩
  let v := D.join l z
  have pv : Vaught.Partition a v w := by
    constructor
    · intro x
      rw [p.cover x,← cov x]
      change _ ↔ (l.region x ∨ s x) ∨ u x
      constructor
      · rintro (h|h|h)
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr h)
      · rintro ((h|h)|h)
        · exact .inl h
        · exact .inr (.inr h)
        · exact .inr (.inl h)
    · intro x h ux
      exact h.elim (fun lx => p.disjoint x lx ((cov x).mp (.inl ux))) (dis x ux)
  refine ⟨v,w,pv,fun x => ⟨Or.inl,fun h => h.elim id (fun sx => False.elim (vanish x.val sx (x.property.2 n)))⟩,
    fun x => ⟨fun rx => keep x.val rx x.property.2,fun ux => (cov x.val).mp (.inl ux)⟩,?_,unif⟩
  apply Height.ext
  intro k
  constructor
  · exact fun h => (D.space.lambda_bound _ _).mpr (D.space.lambda_of_nu ((D.space.nu_bound _ _).mp h))
  · intro h
    have lBound := ((Height.atMost_max _ _ k).mp
      (show Height.AtMost (heightMax (D.space.lambda l.region) (D.space.lambda z.region)) k
       from D.space.lambda_union l.cl z.cl ▸ h)).1
    rw [hl,← ha] at lBound
    exact (D.space.nu_bound _ _).mpr (fun x vx => (D.space.nu_bound _ _).mp lBound x ((pv.cover x).mpr (.inl vx)))

/-- A clopen partition of the source kernel can be lifted to a partition
of a uniform target into two uniform clopens (Pierce, p. 788). -/
theorem transfer_uniform {a : C.Piece} {b : D.Piece} {l r : C.Piece}
    (h : K.Tracks a b) (hb : D.space.nu b.region = D.space.lambda b.region)
    (p : Vaught.Partition a l r) :
    ∃ l' r', Vaught.Partition b l' r' ∧ K.Tracks l l' ∧ K.Tracks r r' ∧
      D.space.nu l'.region = D.space.lambda l'.region ∧ D.space.nu r'.region = D.space.lambda r'.region := by
  classical
  obtain ⟨q,hq⟩ := K.image_clopen l
  let v := D.meet b q
  let w := D.meet b (D.neg q)
  have part : Vaught.Partition b v w := by
    constructor
    · intro x
      exact ⟨fun bx => by
        by_cases qx : q.region x
        · exact .inl ⟨bx,qx⟩
        · exact .inr ⟨bx,b.sub x bx,qx⟩,
        fun split => split.elim And.left And.left⟩
    · exact fun _ vx wx => wx.2.2 vx.2
  have vTracks : K.Tracks l v := fun x => ⟨fun lx =>
    ⟨(h x).mp ((p.cover x.val).mpr (.inl lx)),(hq x).mp lx⟩,fun vx => (hq x).mpr vx.2⟩
  have wTracks : K.Tracks r w := fun x => ⟨fun rx =>
    ⟨(h x).mp ((p.cover x.val).mpr (.inr rx)),(K.toFun x).property.1,
      fun qx => p.disjoint x.val ((hq x).mpr qx) rx⟩,
    fun wx => ((p.cover x.val).mp ((h x).mpr wx.1)).elim
      (fun lx => False.elim (wx.2.2 ((hq x).mp lx))) id⟩
  have unionEq : union v.region w.region = b.region := funext (fun x => propext (part.cover x).symm)
  have maxEq := (D.space.lambda_union v.cl w.cl).symm.trans (congrArg D.space.lambda unionEq)
  rcases max_eq_side (D.space.lambda v.region) (D.space.lambda w.region) with hv|hw
  · obtain ⟨v',w',pv,vl,wl,hv',hw'⟩ := uniformize_small part hb (hv.trans maxEq)
    exact ⟨v',w',pv,fun x => (vTracks x).trans (vl _),fun x => (wTracks x).trans (wl _),hv',hw'⟩
  · have flip {c q₁ q₂ : D.Piece} (t : Vaught.Partition c q₁ q₂) : Vaught.Partition c q₂ q₁ :=
      ⟨fun x => (t.cover x).trans or_comm,fun x hx hy => t.disjoint x hy hx⟩
    obtain ⟨w',v',pv,wl,vl,hw',hv'⟩ := uniformize_small (flip part) hb (hw.trans maxEq)
    exact ⟨v',w',flip pv,fun x => (vTracks x).trans (vl _),fun x => (wTracks x).trans (wl _),hv',hw'⟩

end KernelMap
end FaithfulBorel.RigidKetonen.PierceStone

namespace FaithfulBorel.RigidKetonen.PierceStone

private noncomputable def mapKernel {C D : Chart} (e : Collapse.Iso C.algebra D.algebra)
    (p : C.KernelPt) : D.KernelPt :=
  let x : C.Pt := ⟨p.val,p.property.1⟩
  ⟨(Chart.pointMap e x).val,(Chart.pointMap e x).property,(Chart.kernel_iff e x).mp p.property.2⟩

/-- Stone duality restricts to a rank-preserving homeomorphism of the kernels. -/
noncomputable def KernelMap.ofIso {C D : Chart} (e : Collapse.Iso C.algebra D.algebra) :
    KernelMap C D where
  toFun := mapKernel e
  invFun := mapKernel e.symm
  left x := Subtype.ext (congrArg (fun z : C.Pt => z.val) (Chart.point_left e ⟨x.val,x.property.1⟩))
  right y := Subtype.ext (congrArg (fun z : D.Pt => z.val) (Chart.point_right e ⟨y.val,y.property.1⟩))
  image_clopen a := ⟨e.toFun a,fun x => (Chart.pointMap_mem e ⟨x.val,x.property.1⟩ a).symm⟩
  preimage_clopen b := ⟨e.invFun b,fun y => (Chart.pointMap_mem e.symm ⟨y.val,y.property.1⟩ b).symm⟩
  rank_eq x := Chart.rank_iso e ⟨x.val,x.property.1⟩

private theorem countableMap {A B : Type} (h : CountableIndex A) (f : A → B)
    (surj : ∀ b, ∃ a, f a = b) : CountableIndex B := by
  obtain ⟨g,hg⟩ := h
  refine ⟨fun n => f (g n), fun b => ?_⟩
  obtain ⟨a,ha⟩ := surj b
  obtain ⟨n,hn⟩ := hg a
  exact ⟨n,(congrArg f hn).trans ha⟩

private theorem countablePair {A B : Type} (h : CountableIndex A) (k : CountableIndex B) :
    CountableIndex (A × B) := by
  classical
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  let code (z : Nat × Nat) := SpecialSplit.pairCode z.1 z.2
  let read (n : Nat) := if e : ∃ p, code p = n then e.choose else (0,0)
  have back (p) : read (code p) = p := by
    have e : ∃ q, code q = code p := ⟨p,rfl⟩
    simp only [read,dite_eq_left e]
    obtain ⟨l,r⟩ := SpecialSplit.pairCode_injective e.choose_spec
    exact Prod.ext l r
  refine ⟨fun n => (f (read n).1,g (read n).2),fun p => ?_⟩
  obtain ⟨n,hn⟩ := hf p.1
  obtain ⟨m,hm⟩ := hg p.2
  exact ⟨code (n,m),(congrArg (fun z : Nat × Nat => (f z.1,g z.2)) (back (n,m))).trans (Prod.ext hn hm)⟩

/-- A factor of a finite product of countable block algebras is countable. -/
theorem countable_clopenFactor {L : Type} {block : L → Structure}
    (count : ∀ l, CountableIndex (block l).carrier) {B : Structure}
    (p : ClopenFactor block B) : CountableIndex B.carrier := by
  induction p with
  | whole a => exact count a
  | congr _ e ih =>
    obtain ⟨e⟩ := e
    exact countableMap ih e.toFun (fun y => ⟨e.invFun y,e.right y⟩)
  | prod _ _ l r => exact countablePair l r
  | @left X Y _ ih => exact countableMap ih Prod.fst (fun x => ⟨(x,Y.bot),rfl⟩)
  | @right X Y _ ih => exact countableMap ih Prod.snd (fun y => ⟨(X.bot,y),rfl⟩)

end FaithfulBorel.RigidKetonen.PierceStone

namespace FaithfulBorel.RigidKetonen.PierceStone.Vaught

variable {C D : Chart}

namespace Partition
variable {a l r : C.Piece} (P : Partition a l r)

include P

theorem left_sub : inside l.region a.region := fun x h => (P.cover x).mpr (.inl h)
theorem right_sub : inside r.region a.region := fun x h => (P.cover x).mpr (.inr h)

theorem restrict_left (u : C.Piece) (ha : inside u.region a.region) :
    Partition u (C.meet u l) (C.meet u r) where
  cover x := ⟨fun ux => ((P.cover x).mp (ha x ux)).elim (fun h => .inl ⟨ux,h⟩) (fun h => .inr ⟨ux,h⟩),
    fun h => h.elim And.left And.left⟩
  disjoint x h k := P.disjoint x h.2 k.2

theorem restrict_right (u : C.Piece) (ha : inside u.region a.region) :
    Partition u (C.meet l u) (C.meet r u) where
  cover x := ⟨fun ux => ((P.cover x).mp (ha x ux)).elim (fun h => .inl ⟨h,ux⟩) (fun h => .inr ⟨h,ux⟩),
    fun h => h.elim And.right And.right⟩
  disjoint x h k := P.disjoint x h.1 k.1

omit P in
theorem join_parts {x y : C.Piece} (h : ∀ p, x.region p → ¬y.region p) :
    Partition (C.join x y) x y := ⟨fun _ => Iff.rfl,h⟩

/-- Regroup two binary partitions by columns. -/
theorem columns {p q u v : C.Piece} (L : Partition l p q) (R : Partition r u v) :
    Partition a (C.join p u) (C.join q v) where
  cover x := by
    rw [P.cover,L.cover,R.cover]
    constructor
    · rintro ((h|h)|(h|h))
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inr h)
    · rintro ((h|h)|(h|h))
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inr h)
  disjoint x := by
    rintro (p|u) (q|v)
    · exact L.disjoint x p q
    · exact P.disjoint x (L.left_sub x p) (R.right_sub x v)
    · exact P.disjoint x (L.right_sub x q) (R.left_sub x u)
    · exact R.disjoint x u v

end Partition

inductive AdditiveClosure (rel : C.Piece → D.Piece → Prop) : C.Piece → D.Piece → Prop where
  | basic {a b} : rel a b → AdditiveClosure rel a b
  | join {a b l r v w} : Partition a l r → Partition b v w →
    AdditiveClosure rel l v → AdditiveClosure rel r w → AdditiveClosure rel a b

namespace AdditiveClosure

variable {rel : C.Piece → D.Piece → Prop}

theorem symm {a b} (h : AdditiveClosure rel a b) : AdditiveClosure (fun y x => rel x y) b a := by
  induction h with
  | basic h => exact .basic h
  | join p q _ _ ih jh => exact .join q p ih jh

theorem map {alt : C.Piece → D.Piece → Prop} (f : ∀ x y, rel x y → alt x y) {a b}
    (h : AdditiveClosure rel a b) : AdditiveClosure alt a b := by
  induction h with
  | basic h => exact .basic (f _ _ h)
  | join p q _ _ ih jh => exact .join p q ih jh

theorem inhabited (test : ∀ {a b}, rel a b → ((∃ x, a.region x) ↔ (∃ y, b.region y)))
    {a b} (h : AdditiveClosure rel a b) : (∃ x, a.region x) ↔ (∃ y, b.region y) := by
  induction h with
  | basic h => exact test h
  | join p q _ _ ih jh =>
    constructor
    · rintro ⟨x,hx⟩
      rcases (p.cover x).mp hx with l|r
      · obtain ⟨y,hy⟩ := ih.mp ⟨x,l⟩; exact ⟨y,q.left_sub y hy⟩
      · obtain ⟨y,hy⟩ := jh.mp ⟨x,r⟩; exact ⟨y,q.right_sub y hy⟩
    · rintro ⟨y,hy⟩
      rcases (q.cover y).mp hy with l|r
      · obtain ⟨x,hx⟩ := ih.mpr ⟨y,l⟩; exact ⟨x,p.left_sub x hx⟩
      · obtain ⟨x,hx⟩ := jh.mpr ⟨y,r⟩; exact ⟨x,p.right_sub x hx⟩

theorem split (base : ∀ {a b}, rel a b → ∀ l r, Partition a l r →
    ∃ v w, Partition b v w ∧ AdditiveClosure rel l v ∧ AdditiveClosure rel r w)
    {a b} (h : AdditiveClosure rel a b) : ∀ l r, Partition a l r →
    ∃ v w, Partition b v w ∧ AdditiveClosure rel l v ∧ AdditiveClosure rel r w := by
  induction h with
  | basic h => exact base h
  | @join a b c d e f p q _ _ ih jh =>
    intro l r partition
    obtain ⟨u,v,pu,lu,rv⟩ := ih _ _ (partition.restrict_left c p.left_sub)
    obtain ⟨w,z,pw,lw,rz⟩ := jh _ _ (partition.restrict_left d p.right_sub)
    have disj₁ := fun x ux wx => q.disjoint x (pu.left_sub x ux) (pw.left_sub x wx)
    have disj₂ := fun x vx zx => q.disjoint x (pu.right_sub x vx) (pw.right_sub x zx)
    exact ⟨_,_,q.columns pu pw,
      .join (p.restrict_right l partition.left_sub) (Partition.join_parts disj₁) lu lw,
      .join (p.restrict_right r partition.right_sub) (Partition.join_parts disj₂) rv rz⟩

end AdditiveClosure
end FaithfulBorel.RigidKetonen.PierceStone.Vaught

/-! The uniform case of the uniqueness theorem for Boolean Stone spaces
of Cantor–Bendixson height at most ω (Pierce 1.10.1, pp. 787–788). -/
namespace FaithfulBorel.RigidKetonen.PierceStone.UniformClassification

open Vaught (Partition AdditiveClosure)
open FiniteScattered (Same)
variable {C D : Chart}

abbrev Uniform (a : C.Piece) := C.space.nu a.region = C.space.lambda a.region
def FiniteHeight (a : C.Piece) := ∃ n, ∀ x, a.region x → ¬C.space.layer n x

private theorem finite_lambda {a : C.Piece} (h : FiniteHeight a) (k : Nat) : C.space.LambdaAt a.region k := by
  obtain ⟨n,hn⟩ := h
  have eq : C.space.residue a.region k = inter a.region (C.space.layer k) :=
    funext (fun x => propext ⟨fun r => ⟨r.1,r.2.1⟩,
      fun ⟨ax,l⟩ => ⟨ax,l,fun ker => hn x ax (ker n)⟩⟩)
  change C.space.Closed _
  rw [eq]
  exact C.space.closed_inter (C.space.closed_clopen a.cl) (C.space.layer_closed k)

private theorem kernel_witness {a : C.Piece} (unif : Uniform a) (inh : ∃ x, a.region x) :
    ∃ x : C.KernelPt, a.region x.val := by
  classical
  apply Classical.byContradiction
  intro h
  have miss x (ax : a.region x) : ¬C.space.kernel x := fun k => h ⟨⟨x,a.sub x ax,k⟩,ax⟩
  have fin := C.space.finite_if_scattered a.cl miss
  have lim := (C.space.lambda_bound _ 0).mpr (finite_lambda fin 0)
  rw [← unif] at lim
  obtain ⟨x,hx⟩ := inh
  exact miss x hx ((C.space.nu_bound _ 0).mp lim x hx trivial)

private structure Pieces (a : C.Piece) where
  core : C.Piece
  tail : C.Piece
  part : Partition a core tail
  uniform : Uniform core
  keeps : ∀ x : C.KernelPt, core.region x.val ↔ a.region x.val
  finite : FiniteHeight tail

private theorem split_exists (a : C.Piece) : Nonempty (Pieces a) := by
  obtain ⟨u,s,cu,cs,dis,cov,hu,_,keep,n,finite⟩ := C.space.split_uniform a.cl
  have cover (x) : a.region x ↔ u x ∨ s x := Iff.of_eq (congrFun cov.symm x)
  let l : C.Piece := ⟨u,cu,fun x ux => a.sub x ((cover x).mpr (.inl ux))⟩
  let r : C.Piece := ⟨s,cs,fun x sx => a.sub x ((cover x).mpr (.inr sx))⟩
  exact ⟨⟨l,r,⟨cover,dis⟩,hu,fun x => ⟨fun ux => (cover _).mpr (.inl ux),
    fun ax => keep _ ax x.property.2⟩,n,finite⟩⟩

private theorem finite_join {s t : C.Piece} (hs : FiniteHeight s) (ht : FiniteHeight t) :
    FiniteHeight (C.join s t) := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  exact ⟨max i j,fun x hx k => hx.elim
    (fun h => hi x h (C.space.layer_mono (Nat.le_max_left _ _) x k))
    (fun h => hj x h (C.space.layer_mono (Nat.le_max_right _ _) x k))⟩

private theorem uniform_remainder {a v u : D.Piece} (p : Partition a v u)
    (ua : Uniform a) (fv : FiniteHeight v) : Uniform u := by
  have eq : union v.region u.region = a.region := funext fun x => propext (p.cover x).symm
  apply Height.ext
  intro k
  constructor
  · intro h
    exact (D.space.lambda_bound _ _).mpr (D.space.lambda_of_nu ((D.space.nu_bound _ _).mp h))
  · intro h
    have hwhole : Height.AtMost (D.space.lambda a.region) k := by
      rw [← eq,D.space.lambda_union v.cl u.cl,Height.atMost_max]
      exact ⟨(D.space.lambda_bound _ _).mpr (finite_lambda fv _),h⟩
    rw [← ua] at hwhole
    exact (D.space.nu_bound _ _).mpr (fun x ux => (D.space.nu_bound _ _).mp hwhole x (p.right_sub x ux))

/-- Remove from the target a scattered clopen matching the whole scattered
part demanded by the source split. Its complement stays uniform and
contains all the same kernel points. -/
private theorem remove_scattered {a s : C.Piece} {b : D.Piece} (fs : FiniteHeight s)
    (sub : inside s.region a.region) (height : C.space.nu a.region = D.space.lambda b.region)
    (ub : Uniform b) :
    ∃ t u, Partition b t u ∧ Same s t ∧ Uniform u ∧
      ∀ y : D.KernelPt, u.region y.val ↔ b.region y.val := by
  by_cases nonempty : ∃ x, s.region x
  · obtain ⟨k,stop⟩ := fs
    obtain ⟨n,_,xs,top⟩ := topLayer_exists s.cl nonempty stop
    have high : ¬D.space.LambdaAt b.region n := by
      intro h
      have h' := (D.space.lambda_bound _ _).mpr h
      rw [← height] at h'
      have hn := (C.space.nu_bound _ _).mp h'
      have find : ∃ x, x∈xs := by cases e : xs with
        | nil => exact (top.nonempty e).elim
        | cons x l => exact ⟨x,by simp⟩
      obtain ⟨x,hx⟩ := find
      obtain ⟨sx,lx⟩ := (top.points x).mpr hx
      exact stop x sx (hn x (sub x sx) lx k)
    obtain ⟨ys,nodup,len,v,cl,vb,hit,van⟩ := D.space.extract_scattered b.cl n xs.length (.inl high)
    let t : D.Piece := ⟨v,cl,fun x vx => b.sub x (vb x vx)⟩
    let u := D.meet b (D.neg t)
    have part : Partition b t u :=
      ⟨fun x => ⟨fun bx => by by_cases tx : t.region x
                              · exact .inl tx
                              · exact .inr ⟨bx,b.sub x bx,tx⟩,
        fun h => h.elim (vb x) And.left⟩,fun _ l r => r.2.2 l⟩
    have ysne : ys ≠ [] := by
      rintro rfl
      cases e : xs with
      | nil => exact top.nonempty e
      | cons x l => simp [e] at len
    exact ⟨t,u,part,.inr ⟨n,xs,ys,top,⟨nodup,ysne,hit,van⟩,len.symm⟩,
      uniform_remainder part ub ⟨n+1,van⟩,fun y => ⟨And.left,
        fun by' => ⟨by',y.property.1,fun vy => van _ vy (y.property.2 _)⟩⟩⟩
  · exact ⟨D.empty,b,⟨fun _ => ⟨Or.inr,fun h => h.elim False.elim id⟩,fun _ v => v.elim⟩,
      .inl ⟨fun x sx => nonempty ⟨x,sx⟩,fun _ => id⟩,ub,fun _ => Iff.rfl⟩

def Primitive (K : KernelMap C D) (a : C.Piece) (b : D.Piece) :=
  Same a b ∨ (K.Tracks a b ∧ Uniform a ∧ Uniform b)

private theorem primitive_symm (K : KernelMap C D) {a b} : Primitive K a b ↔ Primitive K.symm b a :=
  ⟨fun h => h.elim (fun s => .inl s.symm) (fun ⟨tr,ua,ub⟩ => .inr ⟨K.tracks_symm.mpr tr,ub,ua⟩),
   fun h => h.elim (fun s => .inl s.symm) (fun ⟨tr,ub,ua⟩ => .inr ⟨K.tracks_symm.mp tr,ua,ub⟩)⟩

private theorem primitive_splits (K : KernelMap C D) {a b} (h : Primitive K a b) (l r)
    (part : Partition a l r) : ∃ v w, Partition b v w ∧ AdditiveClosure (Primitive K) l v ∧
      AdditiveClosure (Primitive K) r w := by
  rcases h with h|⟨track,ua,ub⟩
  · obtain ⟨v,w,Q,lv,rw⟩ := FiniteScattered.match_partition h part
    exact ⟨v,w,Q,.basic (.inl lv),.basic (.inl rw)⟩
  obtain ⟨L⟩ := split_exists l
  obtain ⟨R⟩ := split_exists r
  let s := C.join L.tail R.tail
  have sa : inside s.region a.region := fun x h => h.elim
    (fun t => part.left_sub x (L.part.right_sub x t)) (fun t => part.right_sub x (R.part.right_sub x t))
  have sp : Partition s L.tail R.tail := Partition.join_parts
    (fun x lt rt => part.disjoint x (L.part.right_sub x lt) (R.part.right_sub x rt))
  obtain ⟨t,u,p,st,uu,keep⟩ := remove_scattered (finite_join L.finite R.finite) sa
    (ua.trans (K.lambda_eq track)) ub
  obtain ⟨tl,tr,pt,ls,rs⟩ := FiniteScattered.match_partition st sp
  have track' := K.tracks_of_kernel_agreement track (a':=a) (b':=u) (fun _ => Iff.rfl) keep
  obtain ⟨ul,ur,pu,ku,kv,ulu,uru⟩ := K.transfer_uniform track' uu part
  have lu := K.tracks_of_kernel_agreement ku (a':=L.core) (b':=ul) L.keeps (fun _ => Iff.rfl)
  have ru := K.tracks_of_kernel_agreement kv (a':=R.core) (b':=ur) R.keeps (fun _ => Iff.rfl)
  let vl := D.join tl ul
  let vr := D.join tr ur
  have lp : Partition vl ul tl := ⟨fun _ => or_comm,
    fun x ux tx => p.disjoint x (pt.left_sub x tx) (pu.left_sub x ux)⟩
  have rp : Partition vr ur tr := ⟨fun _ => or_comm,
    fun x ux tx => p.disjoint x (pt.right_sub x tx) (pu.right_sub x ux)⟩
  exact ⟨vl,vr,p.columns pt pu,.join L.part lp (.basic (.inr ⟨lu,L.uniform,ulu⟩)) (.basic (.inl ls)),
    .join R.part rp (.basic (.inr ⟨ru,R.uniform,uru⟩)) (.basic (.inl rs))⟩

private theorem primitive_inhabited (K : KernelMap C D) {a b} (h : Primitive K a b) :
    (∃ x, a.region x) ↔ (∃ y, b.region y) := by
  have forward {X Y : Chart} (J : KernelMap X Y) (x : X.Piece) (y : Y.Piece)
      (g : Primitive J x y) (occ : ∃ p, x.region p) : ∃ q, y.region q := by
    rcases g with (⟨m,_⟩|⟨_,_,ys,_,Z,_⟩) | ⟨tr,ux,_⟩
    · obtain ⟨p,hp⟩ := occ; exact (m p hp).elim
    · obtain ⟨q,hq⟩ : ∃ q, q∈ys := by cases e : ys with
        | nil => exact (Z.nonempty e).elim
        | cons z zs => exact ⟨z,by simp⟩
      exact ⟨q,((Z.points q).mpr hq).1⟩
    · obtain ⟨p,hp⟩ := kernel_witness ux occ
      exact ⟨_,(tr p).mp hp⟩
  exact ⟨forward K _ _ h,forward K.symm _ _ ((primitive_symm K).mp h)⟩

/-- A rank-preserving homeomorphism of the two perfect kernels determines
the countable clopen algebras of uniform charts, including empty charts. -/
theorem isomorphic (K : KernelMap C D) (countC : CountableIndex C.Piece)
    (countD : CountableIndex D.Piece) (uc : Uniform C.full) (ud : Uniform D.full) :
    Isomorphic C.algebra D.algebra := by
  let P := Primitive K
  apply Vaught.isomorphic (countC:=countC) (countD:=countD)
  refine {
    rel := AdditiveClosure P
    full := .basic (.inr ⟨K.tracks_full,uc,ud⟩)
    nonempty_iff := fun h => h.inhabited (primitive_inhabited K)
    split_left := fun h => h.split (primitive_splits K)
    split_right := ?_ }
  intro a b h l r p
  have swapped := h.symm.map (fun x y g => (primitive_symm K).mp g)
  obtain ⟨v,w,q,lv,rw⟩ := swapped.split (primitive_splits K.symm) l r p
  exact ⟨v,w,q,lv.symm.map (fun x y g => (primitive_symm K).mpr g),
    rw.symm.map (fun x y g => (primitive_symm K).mpr g)⟩

end FaithfulBorel.RigidKetonen.PierceStone.UniformClassification

/-! # Ranked blocks from Stone charts

The block interface in `RigidKetonen` requires product laws for both
heights, a uniform/scattered decomposition, and finite-scattered absorption.
These conclusions are derived here for the clopen algebras of actual charts.
-/

namespace FaithfulBorel.RigidKetonen.PierceStone

namespace Chart

noncomputable def countableBoolean (C : Chart) (count : CountableIndex C.Piece) :
    KetonenInterface.CountableBoolean C.algebra := by
  classical
  let enum := count.choose
  have surj := count.choose_spec
  exact {
    code := fun x => (surj x).choose
    inj := fun {x y} h => (surj x).choose_spec.symm.trans
      ((congrArg enum h).trans (surj y).choose_spec)
    inf := C.ops.inf, sup := C.ops.sup, neg := C.ops.neg, bounds := C.ops.bounds
    refl := C.ops.refl, trans := C.ops.trans, meet := C.ops.meet, join := C.ops.join
    meet_neg := C.ops.meet_neg, join_neg := C.ops.join_neg, distribute := C.ops.distribute }

def Bounded (C : Chart) : Prop :=
  ∀ x, C.support x → C.space.kernel x → C.space.derivative C.space.kernel x

end Chart

/-- Remaining Stone representation input. In the manuscript the charts
are constructed from measures on the free countable Boolean algebra.
The kernel invariant is required only on products and clopen pieces of
the represented blocks. Equal labels identify the ranked kernels of uniform
pieces. Their Boolean-algebra isomorphism follows from §1.10. -/
structure BlockRealization (L : Type) [Add L] [Zero L] (trace : L → DoubleTrace) where
  chart : L → Chart
  countable : ∀ a, CountableIndex (chart a).Piece
  bounded : ∀ a, (chart a).Bounded
  zero_empty : ∀ p, ¬ (chart 0).support p
  kernel : ∀ {B}, ClopenFactor (fun l => (chart l).algebra) B → L
  whole_label : ∀ l, kernel (.whole l) = l
  iso_label : ∀ {B D} (b : ClopenFactor _ B) (d : ClopenFactor _ D),
    Isomorphic B D → kernel b = kernel d
  partition_label : ∀ {X Y} (p : ClopenFactor _ (Times X Y)), kernel p.left + kernel p.right = kernel p
  add_zero : ∀ l : L, l + 0 = l
  uniform : ∀ l, (chart l).space.nu (chart l).support = (chart l).space.lambda (chart l).support
  full_height : ∀ l, trace l = DoubleTrace.full → (chart l).space.nu (chart l).support = none
  equal_label_kernels : ∀ {C D : Chart} (c : ClopenFactor _ C.algebra) (d : ClopenFactor _ D.algebra),
    C.space.nu C.support = C.space.lambda C.support →
    D.space.nu D.support = D.space.lambda D.support →
    kernel c = kernel d → Nonempty (KernelMap C D)
  empty_kernel : ∀ {C : Chart} (c : ClopenFactor _ C.algebra),
    (∀ x, C.support x → ¬ C.space.kernel x) → kernel c = 0

namespace BlockRealization
variable {L : Type} [Add L] [Zero L] {trace : L → DoubleTrace} (G : BlockRealization L trace)

private theorem class_has_chart {B} (b : ClopenFactor (fun l => (G.chart l).algebra) B) :
    HasChart B := hasChart_clopenFactor (fun l => ⟨G.chart l,Isomorphic.refl _⟩) b

noncomputable def rankedBlocks : RankedBlocks L trace where
  algebra l := (G.chart l).algebra
  boolean l := (G.chart l).countableBoolean (G.countable l)
  zero_trivial := Chart.Piece.ext (fun p => ⟨False.elim,G.zero_empty p⟩)
  kernel := G.kernel
  whole_label := G.whole_label
  iso_label := G.iso_label
  partition_label := G.partition_label
  add_zero := G.add_zero
  nu := nuOf
  lambda := lambdaOf
  nu_product a b := (heights_product (G.class_has_chart (a.prod b))).1
  lambda_product a b := (heights_product (G.class_has_chart (a.prod b))).2
  FiniteScattered := FiniteScattered
  uniform_block l := (nuOf_chart (Isomorphic.refl (G.chart l).algebra)).trans
    ((G.uniform l).trans (lambdaOf_chart (Isomorphic.refl (G.chart l).algebra)).symm)
  full_height l h := (nuOf_chart (Isomorphic.refl (G.chart l).algebra)).trans (G.full_height l h)
  classify_uniform a b ha hb labs := by
    obtain ⟨C,hC⟩ := G.class_has_chart a
    obtain ⟨D,hD⟩ := G.class_has_chart b
    rw [nuOf_chart hC,lambdaOf_chart hC] at ha
    rw [nuOf_chart hD,lambdaOf_chart hD] at hb
    have equalLabels := (G.iso_label a (a.congr hC) hC).symm.trans
      (labs.trans (G.iso_label b (b.congr hD) hD))
    obtain ⟨K⟩ := G.equal_label_kernels _ _ ha hb equalLabels
    have countC := countable_clopenFactor G.countable (a.congr hC)
    have countD := countable_clopenFactor G.countable (b.congr hD)
    exact hC.trans ((UniformClassification.isomorphic K countC countD ha hb).trans hD.symm)
  split_uniform b := split_algebra (G.class_has_chart b)
  scattered_kernel b h := by
    obtain ⟨C,hC,n,hn⟩ := h
    exact (G.iso_label b (b.congr hC) hC).trans (G.empty_kernel _ (fun x hx hk => hn x hx (hk n)))

end BlockRealization
end FaithfulBorel.RigidKetonen.PierceStone

/-! ## Ranks induced by measures

For the finite/ω trace coordinates, height ≤ n says exactly that the ω
coordinate vanishes and all finite coordinates from n onwards vanish.
A height valuation on clopens induces a rank at each point. Compactness
shows that each nonempty clopen contains a point attaining its height.
-/
namespace FaithfulBorel.RigidKetonen
namespace DoubleTrace
open PierceStone

def HeightBound : DoubleTrace → Nat → Prop
  | .identity, _ => True
  | .values f, n => f none = some 0 ∧ ∀ k ≥ n, f (some k) = some 0

theorem heightBound_mono {u n m} (h : HeightBound u n) (hn : n ≤ m) : HeightBound u m := by
  cases u with
  | identity => trivial
  | values f => exact ⟨h.1,fun k hk => h.2 k (Nat.le_trans hn hk)⟩

noncomputable def height (u : DoubleTrace) : Option Nat := Height.first (HeightBound u)

theorem height_bound (u n) : Height.AtMost (height u) n ↔ HeightBound u n :=
  Height.atMost_first heightBound_mono n

private theorem coord_zero (x y : Option Nat) :
    sumAt x y = some 0 ↔ x = some 0 ∧ y = some 0 := by
  cases x <;> cases y <;> simp [sumAt]

theorem height_plus (u v : DoubleTrace) : height (plus u v) = heightMax (height u) (height v) := by
  apply Height.ext
  intro n
  rw [height_bound,Height.atMost_max,height_bound,height_bound]
  cases u with
  | identity => cases v <;> exact ⟨fun h => ⟨trivial,h⟩,And.right⟩
  | values f =>
    cases v with
    | identity => exact ⟨fun h => ⟨h,trivial⟩,And.left⟩
    | values g =>
      exact ⟨fun ⟨h,w⟩ => ⟨⟨((coord_zero _ _).mp h).1,fun i hi => ((coord_zero _ _).mp (w i hi)).1⟩,
        ⟨((coord_zero _ _).mp h).2,fun i hi => ((coord_zero _ _).mp (w i hi)).2⟩⟩,
        fun ⟨⟨a,b⟩,c,d⟩ => ⟨(coord_zero _ _).mpr ⟨a,c⟩,fun i hi => (coord_zero _ _).mpr ⟨b i hi,d i hi⟩⟩⟩

theorem height_full : height full = none := Height.ext (fun n =>
  ⟨(fun h => by have e := ((height_bound full n).mp h).1; cases e),False.elim⟩)

theorem height_identity : height identity = some 0 :=
  Height.ext (fun n => ⟨fun _ => Nat.zero_le n,fun _ => (height_bound identity n).mpr trivial⟩)
end DoubleTrace

namespace PierceStone

structure HeightValuation (C : Chart) where
  height : C.Piece → Option Nat
  empty : height C.empty = some 0
  join : ∀ u v, height (C.join u v) = heightMax (height u) (height v)

namespace HeightValuation
variable {C : Chart} (V : HeightValuation C)

def LocalBound (p : C.space.Point) (k : Nat) :=
  ∃ u : C.Piece, u.region p ∧ Height.AtMost (V.height u) k

private theorem bound_mono {h : Option Nat} {k j} (b : Height.AtMost h k)
    (le : k ≤ j) : Height.AtMost h j := by
  cases h with
  | none => exact b.elim
  | some n => exact Nat.le_trans b le

noncomputable def rank (p : C.space.Point) := Height.first (V.LocalBound p)

theorem rank_bound (p k) : Height.AtMost (V.rank p) k ↔ V.LocalBound p k :=
  Height.atMost_first (fun ⟨u,up,h⟩ nk => ⟨u,up,bound_mono h nk⟩) k

theorem closed_superlevel (k) : C.space.Closed (fun p => C.support p ∧ ¬ Height.AtMost (V.rank p) k) := by
  intro p h
  by_cases s : C.support p
  · obtain ⟨u,up,b⟩ := (V.rank_bound p k).mp (Classical.byContradiction (fun neg => h ⟨s,neg⟩))
    exact ⟨u.region,u.cl,up,fun z uz hz => hz.2 ((V.rank_bound z k).mpr ⟨u,uz,b⟩)⟩
  · exact ⟨compl C.support,C.space.compl_clopen C.cl,s,fun _ outside hz => outside hz.1⟩

private def joinList (C : Chart) : List C.Piece → C.Piece
  | [] => C.empty
  | u :: us => C.join u (joinList C us)

private theorem in_joinList {us : List C.Piece} {u} (mem : u ∈ us) {p} (hx : u.region p) :
    (joinList C us).region p := by
  induction us with
  | nil => simp at mem
  | cons v vs ih =>
    rcases List.mem_cons.mp mem with rfl|q
    · exact Or.inl hx
    · exact Or.inr (ih q)

private theorem joinList_bound (k) {us : List C.Piece} (h : ∀ u ∈ us, Height.AtMost (V.height u) k) :
    Height.AtMost (V.height (joinList C us)) k := by
  induction us with
  | nil => simp only [joinList,V.empty]; exact Nat.zero_le k
  | cons v vs ih =>
    rw [joinList,V.join,Height.atMost_max]
    exact ⟨h v (by simp),ih (fun u hu => h u (by simp [hu]))⟩

private theorem sub_bound {u v : C.Piece} (sub : inside u.region v.region) {k}
    (h : Height.AtMost (V.height v) k) : Height.AtMost (V.height u) k := by
  have e : C.join u v = v := Chart.Piece.ext (fun x => ⟨fun p => p.elim (sub x) id,Or.inr⟩)
  have b := (V.join u v).symm.trans (congrArg V.height e)
  exact ((Height.atMost_max _ _ k).mp (b.symm ▸ h)).1

theorem height_bound_iff (a : C.Piece) (k) : Height.AtMost (V.height a) k ↔
    ∀ p, a.region p → Height.AtMost (V.rank p) k := by
  refine ⟨fun h p ap => (V.rank_bound p k).mpr ⟨a,ap,h⟩,?_⟩
  intro h
  let I := {u : C.Piece // Height.AtMost (V.height u) k}
  obtain ⟨us,cover⟩ := C.space.compact_closed_indexed (C.space.closed_clopen a.cl)
    (fun i : I => i.val.region) (fun i => i.val.cl) (fun p ap => by
      obtain ⟨u,up,hu⟩ := (V.rank_bound p k).mp (h p ap)
      exact ⟨⟨u,hu⟩,up⟩)
  refine V.sub_bound (v := joinList C (us.map Subtype.val)) (fun p ap => ?_) (V.joinList_bound k ?_)
  · obtain ⟨i,hi,hp⟩ := cover p ap
    exact in_joinList (List.mem_map.mpr ⟨i,hi,rfl⟩) hp
  · intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact i.property

/-- The height of a nonempty clopen is realized by the rank of one point,
including the case of height ω. -/
theorem attained (a : C.Piece) (ne : ∃ p, a.region p) : ∃ p, a.region p ∧ V.rank p = V.height a := by
  classical
  cases ha : V.height a with
  | some n =>
    have upper := (V.height_bound_iff a n).mp (ha.symm ▸ Nat.le_refl n)
    cases n with
    | zero =>
      obtain ⟨p,hp⟩ := ne
      have e := upper p hp
      cases hr : V.rank p with
      | none => rw [hr] at e; exact e.elim
      | some m =>
        rw [hr] at e
        exact ⟨p,hp,hr.trans (congrArg some (Nat.eq_zero_of_le_zero e))⟩
    | succ m =>
      have h : ∃ p, a.region p ∧ ¬ Height.AtMost (V.rank p) m := by
        apply Classical.byContradiction
        intro miss
        have b := (V.height_bound_iff a m).mpr (fun p ap => Classical.byContradiction (fun t => miss ⟨p,ap,t⟩))
        rw [ha] at b
        exact Nat.not_succ_le_self m b
      obtain ⟨p,hp,hlo⟩ := h
      have hi := upper p hp
      cases hr : V.rank p with
      | none => rw [hr] at hi; exact hi.elim
      | some z =>
        rw [hr] at hi hlo
        change z ≤ m+1 at hi
        change ¬ z ≤ m at hlo
        exact ⟨p,hp,hr.trans (congrArg some (show z=m+1 by omega))⟩
  | none =>
    apply Classical.byContradiction
    intro miss
    let I := {i : C.Piece × Nat // Height.AtMost (V.height i.1) i.2}
    obtain ⟨us,cover⟩ := C.space.compact_closed_indexed (C.space.closed_clopen a.cl)
      (fun i : I => i.val.1.region) (fun i => i.val.1.cl) (fun p ap => by
        cases hr : V.rank p with
        | none => exact False.elim (miss ⟨p,ap,hr⟩)
        | some k =>
          obtain ⟨u,up,hu⟩ := (V.rank_bound p k).mp (hr.symm ▸ Nat.le_refl k)
          exact ⟨⟨(u,k),hu⟩,up⟩)
    have finite (vs : List I) : ∃ k, ∀ i ∈ vs, i.val.2 ≤ k := by
      induction vs with
      | nil => exact ⟨0,by simp⟩
      | cons i is ih =>
        obtain ⟨k,b⟩ := ih
        exact ⟨max i.val.2 k,fun j hj => (List.mem_cons.mp hj).elim
          (fun e => e.symm ▸ Nat.le_max_left _ _) (fun h => Nat.le_trans (b _ h) (Nat.le_max_right _ _))⟩
    obtain ⟨k,hk⟩ := finite us
    have b := (V.height_bound_iff a k).mpr (fun p ap => by
      obtain ⟨i,hi,ip⟩ := cover p ap
      exact (V.rank_bound p k).mpr ⟨i.val.1,ip,bound_mono i.property (hk i hi)⟩)
    rw [ha] at b
    exact b

end HeightValuation
end PierceStone
end FaithfulBorel.RigidKetonen

namespace FaithfulBorel.RigidKetonen.PierceStone
open Vaught

/-- A measure on the relative clopen algebra. Additivity applies to
disjoint pieces, and only the empty clopen receives label zero. -/
structure Measure (C : Chart) (M : Type) [Add M] [Zero M] where
  label : C.Piece → M
  zero_iff : ∀ u, label u = 0 ↔ ∀ p, ¬u.region p
  add : ∀ {a l r}, Partition a l r → label l + label r = label a

namespace Measure
variable {C D : Chart} {M : Type} [Add M] [Zero M] (μ : Measure C M)

def Splits : Prop := ∀ (a : C.Piece) (v w : M), v+w = μ.label a →
  ∃ l r, Partition a l r ∧ μ.label l=v ∧ μ.label r=w

private theorem inhabited_iff {ν : Measure D M} {a b} (e : μ.label a=ν.label b) :
    (∃ x, a.region x) ↔ (∃ y, b.region y) := by
  classical
  have vac := ((μ.zero_iff a).symm.trans (show μ.label a=0 ↔ ν.label b=0 by rw [e])).trans (ν.zero_iff b)
  exact ⟨fun ⟨x,hx⟩ => Classical.byContradiction (fun h => (vac.mpr (fun y hy => h ⟨y,hy⟩)) x hx),
    fun ⟨y,hy⟩ => Classical.byContradiction (fun h => (vac.mp (fun x hx => h ⟨x,hx⟩)) y hy)⟩

private def relation (ν : Measure D M) (hμ : μ.Splits) (hν : ν.Splits)
    (full : μ.label C.full = ν.label D.full) : Relation C D where
  rel a b := μ.label a=ν.label b
  full := full
  nonempty_iff := μ.inhabited_iff
  split_left := by
    intro a b h l r p
    obtain ⟨v,w,q,vl,wr⟩ := hν b _ _ ((μ.add p).trans h)
    exact ⟨v,w,q,vl.symm,wr.symm⟩
  split_right := by
    intro a b h v w q
    exact hμ a _ _ ((ν.add q).trans h.symm)

private theorem cutBoth {a l r : C.Piece} (p : Partition a l r) (u : C.Piece) :
    Partition (C.meet a u) (C.meet l u) (C.meet r u) where
  cover x := ⟨fun ⟨ax,ux⟩ => ((p.cover x).mp ax).elim (fun lx => .inl ⟨lx,ux⟩) (fun rx => .inr ⟨rx,ux⟩),
    fun h => h.elim (fun ⟨lx,ux⟩ => ⟨p.left_sub x lx,ux⟩) (fun ⟨rx,ux⟩ => ⟨p.right_sub x rx,ux⟩)⟩
  disjoint x hx hy := p.disjoint x hx.1 hy.1

private theorem tracked_label (ν : Measure D M) {a b}
    (t : Tree (fun x y => μ.label x=ν.label y) a b) (u v) (h : t.Tracks u v) :
    μ.label (C.meet a u) = ν.label (D.meet b v) := by
  classical
  induction t with
  | @leaf a b eqn =>
    by_cases has : ∃ x, a.region x ∧ u.region x
    · obtain ⟨x,ax,ux⟩ := has
      obtain ⟨y,by'⟩ := (μ.inhabited_iff eqn).mp ⟨x,ax⟩
      have vy := (h x y ⟨ax,by'⟩).mp ux
      have ea : C.meet a u = a := Chart.Piece.ext (fun z => ⟨And.left,fun az => ⟨az,(h z y ⟨az,by'⟩).mpr vy⟩⟩)
      have eb : D.meet b v = b := Chart.Piece.ext (fun z => ⟨And.left,fun bz => ⟨bz,(h x z ⟨ax,bz⟩).mp ux⟩⟩)
      simpa only [ea,eb] using eqn
    · have leftZero := (μ.zero_iff (C.meet a u)).mpr (fun x hx => has ⟨x,hx⟩)
      have rightZero := (ν.zero_iff (D.meet b v)).mpr (fun y hy => by
        obtain ⟨x,ax⟩ := (μ.inhabited_iff eqn).mpr ⟨y,hy.1⟩
        exact has ⟨x,ax,(h x y ⟨ax,hy.1⟩).mpr hy.2⟩)
      exact leftZero.trans rightZero.symm
  | fork p q _ _ ih jh =>
    rw [← μ.add (cutBoth p u),← ν.add (cutBoth q v),
      ih (fun x y m => h x y (.inl m)),jh (fun x y m => h x y (.inr m))]

/-- Equal total labels of two countable splitting measures give a single
Boolean isomorphism preserving the measure on every clopen. -/
theorem isomorphic (ν : Measure D M) (hμ : μ.Splits) (hν : ν.Splits)
    (countC : CountableIndex C.Piece) (countD : CountableIndex D.Piece)
    (full : μ.label C.full = ν.label D.full) :
    ∃ e : Collapse.Iso C.algebra D.algebra, ∀ u : C.Piece, μ.label u = ν.label (e.toFun u) := by
  obtain ⟨e,matchAll⟩ := exists_iso_tracking (μ.relation ν hμ hν full) countC countD
  refine ⟨e,fun u => ?_⟩
  obtain ⟨t,ht⟩ := matchAll u
  have left (w : C.Piece) : C.meet C.full w = w :=
    Chart.Piece.ext (fun x => ⟨And.right,fun wx => ⟨w.sub x wx,wx⟩⟩)
  have right (w : D.Piece) : D.meet D.full w = w :=
    Chart.Piece.ext (fun x => ⟨And.right,fun wx => ⟨w.sub x wx,wx⟩⟩)
  exact (congrArg μ.label (left u)).symm.trans ((μ.tracked_label ν t u (e.toFun u) ht).trans (congrArg ν.label (right _)))

private def difference (a u : C.Piece) := C.meet a (C.neg u)

private theorem subtract {u a : C.Piece} (h : inside u.region a.region) :
    Partition a u (difference a u) where
  cover x := ⟨fun ax => by
    by_cases ux : u.region x
    · exact .inl ux
    · exact .inr ⟨ax,a.sub x ax,ux⟩,
    fun z => z.elim (h x) And.left⟩
  disjoint _ ux dx := dx.2.2 ux

/-- Composition with the bottom trace of the measure yields a height
valuation on arbitrary clopen unions. -/
noncomputable def heightValuation (trace : M → DoubleTrace) (zero : trace 0 = .identity)
    (add : ∀ x y, trace (x+y) = DoubleTrace.plus (trace x) (trace y)) : HeightValuation C := by
  let ht (a : C.Piece) := DoubleTrace.height (trace (μ.label a))
  have part {a l r} (p : Partition a l r) : ht a = heightMax (ht l) (ht r) := by
    simp only [ht,← μ.add p,add,DoubleTrace.height_plus]
  have sub {a l : C.Piece} (h : inside l.region a.region) (k) (bound : Height.AtMost (ht a) k) :
      Height.AtMost (ht l) k := ((Height.atMost_max _ _ k).mp (part (subtract h) ▸ bound)).1
  refine ⟨ht,?_,?_⟩
  · change DoubleTrace.height (trace (μ.label C.empty)) = some 0
    rw [(μ.zero_iff _).mpr (fun _ => id),zero,DoubleTrace.height_identity]
  · intro u v
    let a := C.join u v
    have incl : inside u.region a.region := fun _ => Or.inl
    have dsub : inside (difference a u).region v.region := fun _ hx =>
      hx.1.elim (fun ux => False.elim (hx.2.2 ux)) id
    apply Height.ext
    intro k
    rw [Height.atMost_max]
    exact ⟨fun h => ⟨sub incl k h,sub (fun _ => Or.inr) k h⟩,
      fun ⟨l,r⟩ => (part (subtract incl)).symm ▸ (Height.atMost_max _ _ k).mpr ⟨l,sub dsub k r⟩⟩

end Measure
end FaithfulBorel.RigidKetonen.PierceStone

/-! Pierce 1.11.1–1.11.2, pp. 789–791. Adjoin compact zero-dimensional
spaces along a sequence of points of a compact kernel. A clopen has
clopen restrictions on the kernel and fibers; outside finitely many
fibers it is their full inverse image under the attachment map. -/
namespace FaithfulBorel.RigidKetonen.PierceStone.Attach

variable (K : Space) (p : Nat → K.Point) (T : Nat → Space)
abbrev Pt := Sum K.Point (Σ i, (T i).Point)
def core (x : K.Point) : Pt K T := .inl x
def fiber (i) (x : (T i).Point) : Pt K T := .inr ⟨i,x⟩

def Clopen (u : Region (Pt K T)) : Prop :=
  K.clopen (fun x => u (core K T x)) ∧ (∀ i, (T i).clopen (fun x => u (fiber K T i x))) ∧
    ∃ n, ∀ i ≥ n, ∀ x, u (fiber K T i x) ↔ u (core K T (p i))

def pull (u : Region K.Point) : Region (Pt K T)
  | .inl x => u x
  | .inr ⟨i,_⟩ => u (p i)

theorem pull_clopen {u} (h : K.clopen u) : Clopen K p T (pull K p T u) := by
  refine ⟨h,?_,0,fun _ _ _ => Iff.rfl⟩
  intro i
  change (T i).clopen (fun _ => u (p i))
  by_cases v : u (p i)
  · simpa only [v,eq_self_iff_true] using (T i).whole
  · simpa only [v,eq_self_iff_true] using (T i).empty_clopen

def cylinder (i : Nat) (u : Region (T i).Point) : Region (Pt K T)
  | .inl _ => False
  | .inr ⟨j,x⟩ => if h : j=i then u (h ▸ x) else False

theorem cylinder_here {i} (u : Region (T i).Point) (x) :
    cylinder K T i u (fiber K T i x) ↔ u x := by simp [cylinder,fiber]

theorem cylinder_clopen {i} {u : Region (T i).Point} (h : (T i).clopen u) :
    Clopen K p T (cylinder K T i u) := by
  refine ⟨K.empty_clopen,?_,i+1,?_⟩
  · intro j
    by_cases e : j=i
    · subst j
      simpa [cylinder,fiber] using h
    · simpa [cylinder,fiber,e] using (T j).empty_clopen
  · intro j hj x
    simp [cylinder,core,fiber,show j≠i by omega]

private theorem cutoff {I : Type} (U : I → Region (Pt K T)) (h : ∀ i, Clopen K p T (U i))
    (xs : List I) : ∃ n, ∀ v ∈ xs, ∀ i ≥ n, ∀ x,
      U v (fiber K T i x) ↔ U v (core K T (p i)) := by
  induction xs with
  | nil => exact ⟨0,fun _ mem => by simp at mem⟩
  | cons z zs ih =>
    obtain ⟨m,hm⟩ := (h z).2.2
    obtain ⟨n,hn⟩ := ih
    refine ⟨max m n,?_⟩
    intro v mem i hi x
    rcases List.mem_cons.mp mem with rfl | mem
    · exact hm i (by omega) x
    · exact hn v mem i (by omega) x

private theorem separates {x y : Pt K T} (ne : x≠y) :
    ∃ u, Clopen K p T u ∧ u x ∧ ¬u y := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      obtain ⟨u,h,l,r⟩ := K.separates (fun e => ne (congrArg Sum.inl e))
      exact ⟨_,pull_clopen K p T h,l,r⟩
    | inr y =>
      let c := cylinder K T y.1 (fun _ => True)
      obtain ⟨h,h',n,hn⟩ := cylinder_clopen K p T (i:=y.1) (T y.1).whole
      exact ⟨compl c,⟨K.compl_clopen h, fun i => (T i).compl_clopen (h' i),n,
        fun i hi t => not_congr (hn i hi t)⟩, id, fun miss => miss ((cylinder_here K T _ _).mpr trivial)⟩
  | inr x =>
    obtain ⟨i,x⟩ := x
    cases y with
    | inl _ => exact ⟨_,cylinder_clopen K p T (i:=i) (T i).whole,
        (cylinder_here K T _ _).mpr trivial,id⟩
    | inr y =>
      obtain ⟨j,y⟩ := y
      by_cases e : j=i
      · subst j
        obtain ⟨u,h,l,r⟩ := (T i).separates (x:=x) (y:=y) (fun xy => ne (congrArg (fiber K T i) xy))
        exact ⟨_,cylinder_clopen K p T h,(cylinder_here K T _ _).mpr l,
          fun m => r ((cylinder_here K T _ _).mp m)⟩
      · exact ⟨_,cylinder_clopen K p T (i:=i) (T i).whole,(cylinder_here K T _ _).mpr trivial,
          by simp [cylinder,e]⟩

private theorem finite_fibers {I : Type} (U : I → Region (Pt K T)) (cl : ∀ i, Clopen K p T (U i))
    (all : ∀ i x, ∃ j, U j (fiber K T i x)) (n : Nat) :
    ∃ ws : List I, ∀ i < n, ∀ x, ∃ v ∈ ws, U v (fiber K T i x) := by
  induction n with
  | zero => exact ⟨[],fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨vs,old⟩ := ih
    obtain ⟨zs,new⟩ := (T n).compact_indexed (fun v x => U v (fiber K T n x)) (fun v => (cl v).2.1 n) (all n)
    refine ⟨vs++zs,?_⟩
    intro i hi x
    by_cases eq : i=n
    · subst i
      obtain ⟨z,hz,m⟩ := new x
      exact ⟨z,List.mem_append.mpr (.inr hz),m⟩
    · obtain ⟨z,hz,m⟩ := old i (by omega) x
      exact ⟨z,List.mem_append.mpr (.inl hz),m⟩

/-- A finite subcover of the kernel covers all sufficiently late fibers;
only finitely many compact fibers require further subcovers. -/
def space : Space where
  Point := Pt K T
  clopen := Clopen K p T
  whole := ⟨K.whole,fun i => (T i).whole,0,fun _ _ _ => Iff.rfl⟩
  compl_clopen := fun ⟨hc,hf,n,tail⟩ => ⟨K.compl_clopen hc,fun i => (T i).compl_clopen (hf i),n,
    fun i hi x => not_congr (tail i hi x)⟩
  inter_clopen := fun ⟨c,f,n,tail⟩ ⟨d,g,m,seq⟩ => ⟨K.inter_clopen c d,
    fun i => (T i).inter_clopen (f i) (g i),max n m,
    fun i hi x => and_congr (tail i (by omega) x) (seq i (by omega) x)⟩
  separates := separates K p T
  compact cover cl all := by
    let I := {u : Region (Pt K T) // cover u}
    let U (i : I) := i.val
    have valid (i : I) : Clopen K p T (U i) := cl _ i.property
    obtain ⟨xs,hx⟩ := K.compact_indexed (fun v x => U v (core K T x)) (fun v => (valid v).1)
      (fun x => by obtain ⟨u,h,ux⟩ := all (core K T x); exact ⟨⟨u,h⟩,ux⟩)
    obtain ⟨n,hn⟩ := cutoff K p T U valid xs
    obtain ⟨ys,hy⟩ := finite_fibers K p T U valid (fun i x => by
      obtain ⟨u,h,ux⟩ := all (fiber K T i x); exact ⟨⟨u,h⟩,ux⟩) n
    refine ⟨(xs++ys).map U,?_,?_⟩
    · intro u m; obtain ⟨v,_,rfl⟩ := List.mem_map.mp m; exact v.property
    · intro z
      have emit (v : I) (m : v∈xs ∨ v∈ys) (hv : U v z) :
          joinRegions ((xs++ys).map U) z :=
        ⟨U v,List.mem_map.mpr ⟨v,List.mem_append.mpr m,rfl⟩,hv⟩
      cases z with
      | inl x => obtain ⟨v,m,vx⟩ := hx x; exact emit v (.inl m) vx
      | inr t =>
        by_cases hi : t.1 < n
        · obtain ⟨v,m,vx⟩ := hy t.1 hi t.2; exact emit v (.inr m) vx
        · obtain ⟨v,m,vx⟩ := hx (p t.1); exact emit v (.inl m) ((hn v m _ (by omega) _).mpr vx)

end FaithfulBorel.RigidKetonen.PierceStone.Attach

namespace FaithfulBorel.RigidKetonen.PierceStone.Attach
variable (K : Space) (p : Nat → K.Point) (T : Nat → Space)

private theorem cylinder_mem {i u z} (h : cylinder K T i u z) :
    ∃ x : (T i).Point, z = fiber K T i x ∧ u x := by
  cases z with
  | inl _ => exact h.elim
  | inr y =>
    obtain ⟨j,y⟩ := y
    by_cases e : j=i
    · subst j; exact ⟨y,rfl,(cylinder_here K T u y).mp h⟩
    · simp [cylinder,e] at h

theorem fiber_inj (i) {x y : (T i).Point} (h : fiber K T i x = fiber K T i y) : x=y := by
  injection h with eq
  cases eq
  rfl

/-- The clopen fiber has exactly its intrinsic derivatives. -/
theorem layer_fiber (i n) (x : (T i).Point) :
    (space K p T).layer n (fiber K T i x) ↔ (T i).layer n x := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih =>
    constructor
    · rintro ⟨h,lim⟩
      refine ⟨(ih x).mp h,?_⟩
      intro u cl ux
      obtain ⟨z,ne,cz,lz⟩ := lim (cylinder K T i u) (cylinder_clopen K p T cl) ((cylinder_here K T _ _).mpr ux)
      obtain ⟨v,rfl,uv⟩ := cylinder_mem K T cz
      exact ⟨v,fun vx => ne (congrArg (fiber K T i) vx),uv,(ih v).mp lz⟩
    · rintro ⟨h,lim⟩
      refine ⟨(ih x).mpr h,?_⟩
      intro u cl ux
      obtain ⟨y,ne,uy,ly⟩ := lim _ (cl.2.1 i) ux
      exact ⟨fiber K T i y,fun eq => ne (fiber_inj K T i eq),uy,(ih y).mpr ly⟩

def NoIsolated (K : Space) := ∀ x u, K.clopen u → u x → ∃ y, y≠x ∧ u y

/-- A perfect kernel survives all the finite derivatives. -/
theorem kernel_core (perf : NoIsolated K) (x : K.Point) :
    (space K p T).kernel (core K T x) := by
  intro n
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih x,?_⟩
    intro u cl h
    obtain ⟨y,ne,uy⟩ := perf _ _ cl.1 h
    exact ⟨core K T y,fun eq => ne (Sum.inl.inj eq),uy,ih y⟩

/-- The carrier is the disjoint union of the given kernel and finite-height fibers. -/
theorem outside_kernel (finite : ∀ i, ∃ n, ∀ x, ¬(T i).layer n x) (i) (x : (T i).Point) :
    ¬(space K p T).kernel (fiber K T i x) := by
  obtain ⟨n,vanish⟩ := finite i
  exact fun h => vanish x ((layer_fiber K p T _ _ _).mp (h n))

/-- The finite superlevel sets of the prescribed rank are closed. -/
def Upper (r : K.Point → Option Nat) :=
  ∀ n, K.Closed (fun x => ¬ Height.AtMost (r x) n)

/-- Where fibers survive level n, the anchor belongs to the n-th strict
superlevel. Conversely every neighborhood of each such point is hit
arbitrarily late by anchors of fibers surviving level n. -/
structure Distribution (r : K.Point → Option Nat) : Prop where
  finite : ∀ i, ∃ n, ∀ x, ¬(T i).layer n x
  anchored : ∀ i n, (∃ x, (T i).layer n x) → ¬Height.AtMost (r (p i)) n
  frequent : ∀ x n, (¬Height.AtMost (r x) n) → ∀ u, K.clopen u → u x →
    ∀ N, ∃ i ≥ N, u (p i) ∧ ∃ y, (T i).layer n y

variable {r : K.Point → Option Nat}
theorem rank_core (perf : NoIsolated K) (upper : Upper K r) (dist : Distribution K p T r) (x) :
    (space K p T).rank (fun _ => True) (core K T x) = r x := by
  apply Height.ext
  intro n
  erw [(space K p T).rank_bound]
  constructor
  · rintro ⟨u,cl,ux,avoid⟩
    apply Classical.byContradiction
    intro high
    obtain ⟨N,hN⟩ := cl.2.2
    obtain ⟨i,hi,base,y,ly⟩ := dist.frequent x n high _ cl.1 ux N
    exact avoid (fiber K T i y) ((hN i hi y).mpr base) ⟨trivial,(layer_fiber K p T i n y).mpr ly,
      outside_kernel K p T dist.finite i y⟩
  · intro bound
    obtain ⟨u,cl,ux,low⟩ := upper n x (fun h => h bound)
    refine ⟨pull K p T u,pull_clopen K p T cl,ux,?_⟩
    intro z uz hz
    cases z with
    | inl z => exact hz.2.2 (kernel_core K p T perf z)
    | inr y => exact low (p y.1) uz (dist.anchored y.1 n ⟨y.2,(layer_fiber K p T _ n _).mp hz.2.1⟩)

theorem uniform (perf : NoIsolated K) (upper : Upper K r) (dist : Distribution K p T r) :
    (space K p T).nu (fun _ => True) = (space K p T).lambda (fun _ => True) := by
  let X := space K p T
  apply Height.ext
  intro n
  constructor
  · exact fun h => (X.lambda_bound _ _).mpr (X.lambda_of_nu ((X.nu_bound _ _).mp h))
  · intro h
    have low := (X.lambda_rank_bound X.whole n).mp h
    apply (X.nu_bound _ n).mpr
    intro z _ lz
    cases z with
    | inl z => exact kernel_core K p T perf z
    | inr v =>
      have bound := low (core K T (p v.1)) trivial (kernel_core K p T perf _)
      rw [rank_core K p T perf upper dist] at bound
      exact False.elim (dist.anchored v.1 n ⟨v.2,(layer_fiber K p T _ n _).mp lz⟩ bound)

end FaithfulBorel.RigidKetonen.PierceStone.Attach

namespace FaithfulBorel.RigidKetonen.PierceStone.Attach

abbrev Clopens (S : Space) := {u : Region S.Point // S.clopen u}

theorem count_of_code {A : Type} (d : A) (code : A → Nat)
    (injective : ∀ {x y}, code x = code y → x=y) : CountableIndex A := by
  classical
  let f (n : Nat) := if h : ∃ x, code x=n then h.choose else d
  refine ⟨f,fun x => ⟨code x,?_⟩⟩
  have h : ∃ y, code y=code x := ⟨x,rfl⟩
  simpa only [f,dite_eq_left h] using injective h.choose_spec

private def initialCode (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => SpecialSplit.pairCode (initialCode f n) (f n)

private theorem initialCode_eq (f g : Nat → Nat) (n) (eq : initialCode f n=initialCode g n) :
    ∀ i<n, f i=g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨he,hf⟩ := SpecialSplit.pairCode_injective eq
    intro i hi; by_cases h : i=n
    · exact h ▸ hf
    · exact ih he i (by omega)

theorem clopens_countable (K : Space) (p : Nat → K.Point) (T : Nat → Space)
    (hK : CountableIndex (Clopens K)) (hT : ∀ i, CountableIndex (Clopens (T i))) :
    CountableIndex (Clopens (space K p T)) := by
  classical
  let X := space K p T
  let center (u : Clopens X) : Clopens K := ⟨_,u.property.1⟩
  let slice (u : Clopens X) (i) : Clopens (T i) := ⟨_,u.property.2.1 i⟩
  let N (u : Clopens X) := u.property.2.2.choose
  let name (u : Clopens X) := (hK.choose_spec (center u)).choose
  let names (u : Clopens X) (i) := ((hT i).choose_spec (slice u i)).choose
  let pack (u : Clopens X) := SpecialSplit.pairCode (name u)
    (SpecialSplit.pairCode (N u) (initialCode (names u) (N u)))
  apply count_of_code ⟨_,X.empty_clopen⟩ pack
  intro u v h
  obtain ⟨base,rest⟩ := SpecialSplit.pairCode_injective h
  obtain ⟨bound,pref⟩ := SpecialSplit.pairCode_injective rest
  have centerEq : center u=center v := (hK.choose_spec _).choose_spec.symm.trans
    ((congrArg hK.choose base).trans (hK.choose_spec _).choose_spec)
  have ce (x) : u.val (core K T x) ↔ v.val (core K T x) :=
    Iff.of_eq (congrFun (congrArg Subtype.val centerEq) x)
  apply Subtype.ext
  funext z
  apply propext
  cases z with
  | inl x => exact ce x
  | inr t =>
    obtain ⟨i,x⟩ := t
    by_cases hi : i < N u
    · have same := initialCode_eq (names u) (names v) (N u)
        (pref.trans (congrArg (initialCode (names v)) bound.symm)) i hi
      have se : slice u i = slice v i := ((hT i).choose_spec _).choose_spec.symm.trans
        ((congrArg (hT i).choose same).trans ((hT i).choose_spec _).choose_spec)
      exact Iff.of_eq (congrFun (congrArg Subtype.val se) x)
    · exact (u.property.2.2.choose_spec i (show N u ≤ i by omega) x).trans
        ((ce (p i)).trans (v.property.2.2.choose_spec i (show N v ≤ i by omega) x).symm)

/-- A singleton kernel for the one-point compactification of copies of
the preceding finite-height space. -/
def one : Space where
  Point := Unit
  clopen _ := True
  whole := trivial
  compl_clopen _ := trivial
  inter_clopen _ _ := trivial
  separates := by intro x y h; exact (h (Subsingleton.elim x y)).elim
  compact := by
    intro cover _ all
    obtain ⟨u,hu,m⟩ := all ()
    exact ⟨[u],fun v h => (show v=u by simpa using h) ▸ hu,
      fun x => ⟨u,by simp,(Subsingleton.elim x () : x=()) ▸ m⟩⟩

private theorem one_countable : CountableIndex (Clopens one) := by
  classical
  let code (u : Clopens one) : Nat := if u.val () then 1 else 0
  apply count_of_code ⟨_,one.empty_clopen⟩ code
  intro a b h
  apply Subtype.ext; funext x; cases x
  by_cases p : a.val () <;> by_cases q : b.val () <;> simp_all [code]

structure Shape (n : Nat) where
  space : Space
  countable : CountableIndex (Clopens space)
  live : ∃ y, space.layer n y
  vanish : ∀ y, ¬space.layer (n+1) y

private def firstShape : Shape 0 where
  space := one
  countable := one_countable
  live := ⟨(),trivial⟩
  vanish y := by
    rintro ⟨_,lim⟩
    obtain ⟨z,ne,_,_⟩ := lim _ one.whole trivial
    exact ne (by cases z; cases y; rfl)

private def nextShape (n) (A : Shape n) : Shape (n+1) := by
  let p (_ : Nat) : one.Point := ()
  let T (_ : Nat) := A.space
  let X := space one p T
  let c := core one T ()
  have live (k) (hk : k≤n+1) : X.layer k c := by
    induction k with
    | zero => trivial
    | succ k ih =>
      refine ⟨ih (by omega),?_⟩
      intro u cl uc
      obtain ⟨i,hi⟩ := cl.2.2
      obtain ⟨z,lz⟩ := A.live
      have diff : fiber one T i z ≠ c := by
        change (Sum.inr ⟨i,z⟩ : Pt one T) ≠ Sum.inl ()
        intro e; cases e
      exact ⟨fiber one T i z,diff,(hi i (Nat.le_refl i) z).mpr uc,
        (layer_fiber one p T i k z).mpr (A.space.layer_mono (by omega) z lz)⟩
  have only (z : X.Point) (h : X.layer (n+1) z) : z=c := by
    cases z with
    | inl x => cases x; rfl
    | inr v => exact (A.vanish v.2 ((layer_fiber one p T _ _ _).mp h)).elim
  refine ⟨X,clopens_countable one p T one_countable (fun _ => A.countable),
    ⟨c,live _ (Nat.le_refl _)⟩,?_⟩
  intro z h
  obtain ⟨y,ne,_,ly⟩ := h.2 (fun _ => True) X.whole trivial
  exact ne ((only y ly).trans (only z h.1).symm)

/-- A countable-clopen compact space with prescribed finite last nonempty
derivative. The construction iterates one-point compactification. -/
def finiteShape : ∀ n, Shape n
  | 0 => firstShape
  | n+1 => nextShape n (finiteShape n)

/-- Empty fibers supply dummy stages when a requested superlevel is empty. -/
def noPoints : Space where
  Point := Empty
  clopen _ := True
  whole := trivial
  compl_clopen _ := trivial
  inter_clopen _ _ := trivial
  separates := by intro x; exact x.elim
  compact := by intro _ _ _; exact ⟨[],fun _ h => by simp at h,fun x => x.elim⟩

theorem noPoints_countable : CountableIndex (Clopens noPoints) :=
  ⟨fun _ => ⟨_,noPoints.whole⟩,fun _ => ⟨0,Subtype.ext (funext fun x => x.elim)⟩⟩

end FaithfulBorel.RigidKetonen.PierceStone.Attach

/-! The existence theorem of Pierce 1.11.1, Chapter 21, p. 789, for rank
values from 0 through ω. All spaces, fibers, and attached ranks are
constructed below; no existence or classification theorem is assumed. -/
namespace FaithfulBorel.RigidKetonen.PierceStone.Attach

open SpecialSplit (pairCode pairCode_injective)

private noncomputable def decode (n : Nat) : Nat × Nat := by
  classical
  exact if h : ∃ v : Nat × Nat, pairCode v.1 v.2 = n then h.choose else (0,0)

private theorem decode_pair (i j : Nat) : decode (pairCode i j) = (i,j) := by
  have e : ∃ v : Nat × Nat, pairCode v.1 v.2 = pairCode i j := ⟨(i,j),rfl⟩
  simp only [decode,dite_eq_left e]
  obtain ⟨h,k⟩ := pairCode_injective e.choose_spec
  exact Prod.ext h k

private theorem repeat_bound (i j : Nat) : j ≤ pairCode i j := by
  induction i with
  | zero => simp [pairCode]; omega
  | succ i ih => simp [pairCode]; omega

private structure Packet (K : Space) (r : K.Point → Option Nat) where
  anchor : K.Point
  fiber : Space
  countable : CountableIndex (Clopens fiber)
  finite : ∃ n, ∀ x, ¬fiber.layer n x
  permitted : ∀ k, (∃ x, fiber.layer k x) → ¬Height.AtMost (r anchor) k

private theorem atMost_mono {v : Option Nat} {n k} (h : Height.AtMost v n) (nk : n≤k) :
    Height.AtMost v k := by cases v <;> simp_all [Height.AtMost] <;> omega

private noncomputable def packet (K : Space) (r : K.Point → Option Nat) (d : K.Point)
    (u : Clopens K) (n : Nat) : Packet K r := by
  classical
  by_cases h : ∃ x, u.val x ∧ ¬Height.AtMost (r x) n
  · let F := finiteShape n
    refine ⟨h.choose,F.space,F.countable,⟨n+1,F.vanish⟩,?_⟩
    rintro k ⟨x,hx⟩ low
    have le : k≤n := by
      apply Nat.le_of_not_gt
      intro high; exact F.vanish _ (F.space.layer_mono high x hx)
    exact h.choose_spec.2 (atMost_mono low le)
  · exact ⟨d,noPoints,noPoints_countable,⟨0,fun x => x.elim⟩,fun _ ⟨x,_⟩ => x.elim⟩

private def HasLevel (X : Space) (n : Nat) := ∃ y, X.layer n y

private theorem packet_hits (K : Space) (r : K.Point → Option Nat) (d) (u : Clopens K) (n : Nat)
    (h : ∃ x, u.val x ∧ ¬Height.AtMost (r x) n) :
    u.val (packet K r d u n).anchor ∧ ∃ y, (packet K r d u n).fiber.layer n y := by
  change u.val (packet K r d u n).anchor ∧ HasLevel (packet K r d u n).fiber n
  simp only [packet,dite_eq_left h]
  exact ⟨h.choose_spec.1,(finiteShape n).live⟩

/-- Repeatedly enumerate every pair (clopen neighborhood, finite height).
If the neighborhood hits the prescribed strict superlevel, attach a space
of this finite height at one of its points on that superlevel. -/
private theorem distribution_exists (K : Space) (r : K.Point → Option Nat) (d : K.Point)
    (countable : CountableIndex (Clopens K)) :
    ∃ (p : Nat → K.Point) (T : Nat → Space), (∀ i, CountableIndex (Clopens (T i))) ∧
      Distribution K p T r := by
  obtain ⟨f,onto⟩ := countable
  let req (i : Nat) := decode (decode i).1
  let block (i : Nat) := packet K r d (f (req i).1) (req i).2
  refine ⟨fun i => (block i).anchor,fun i => (block i).fiber,fun i => (block i).countable,
    ⟨fun i => (block i).finite,fun i => (block i).permitted,?_⟩⟩
  intro x n high u cl ux N
  obtain ⟨j,hj⟩ := onto ⟨u,cl⟩
  let i := pairCode (pairCode j n) N
  have req_eq : req i=(j,n) := by simp [req,i,decode_pair]
  refine ⟨i,repeat_bound _ _,?_⟩
  change u (block i).anchor ∧ HasLevel (block i).fiber n
  rw [show block i=packet K r d ⟨u,cl⟩ n by simp only [block,req_eq,hj]]
  exact packet_hits K r d ⟨u,cl⟩ n ⟨x,ux,high⟩

/-- The map identifies the given space homeomorphically with the kernel:
inverse images of clopens are clopen, and every clopen in the original
space is the restriction of a clopen of the realization. -/
structure Realization (K : Space) (r : K.Point → Option Nat) where
  X : Space
  countable : CountableIndex (Clopens X)
  includeCore : K.Point → X.Point
  injective : ∀ {x y}, includeCore x=includeCore y → x=y
  kernel_iff : ∀ z, X.kernel z ↔ ∃ x, includeCore x=z
  preimage_clopen : ∀ u, X.clopen u → K.clopen (fun x => u (includeCore x))
  extend_clopen : ∀ v, K.clopen v → ∃ u, X.clopen u ∧ ∀ x, u (includeCore x) ↔ v x
  rank_eq : ∀ x, X.rank (fun _ => True) (includeCore x) = r x
  uniform : X.nu (fun _ => True) = X.lambda (fun _ => True)

/-- Every upper semicontinuous rank with values ≤ ω on a perfect Stone
kernel with countably many clopens is realized by a uniform Stone space
with countably many clopens. The empty kernel gives the empty space. -/
theorem uniform_realization (K : Space) (countable : CountableIndex (Clopens K))
    (perfect : NoIsolated K) (r : K.Point → Option Nat) (upper : Upper K r) :
    Nonempty (Realization K r) := by
  classical
  by_cases nonempty : Nonempty K.Point
  · obtain ⟨p,T,hT,dist⟩ := distribution_exists K r (Classical.choice nonempty) countable
    refine ⟨{X := space K p T, countable := clopens_countable K p T countable hT
             includeCore := core K T, injective := fun h => Sum.inl.inj h
             kernel_iff := ?_, preimage_clopen := fun _ h => h.1
             extend_clopen := fun v h => ⟨pull K p T v,pull_clopen K p T h,fun _ => Iff.rfl⟩
             rank_eq := rank_core K p T perfect upper dist
             uniform := uniform K p T perfect upper dist}⟩
    intro z
    cases z with
    | inl x => exact ⟨fun _ => ⟨x,rfl⟩,fun _ => kernel_core K p T perfect x⟩
    | inr v =>
      exact ⟨fun h => (outside_kernel K p T dist.finite _ _ h).elim,by rintro ⟨_,eq⟩; cases eq⟩
  · have impossible (x : K.Point) := nonempty ⟨x⟩
    refine ⟨{X := K, countable := countable, includeCore := id, injective := fun h => h
             kernel_iff := fun x => (impossible x).elim, preimage_clopen := fun _ h => h
             extend_clopen := fun v h => ⟨v,h,fun _ => Iff.rfl⟩
             rank_eq := fun x => (impossible x).elim, uniform := ?_}⟩
    apply Height.ext
    intro n
    rw [K.nu_bound,K.lambda_bound]
    have h : K.NuAt (fun _ => True) n := fun x => (impossible x).elim
    exact iff_of_true h (K.lambda_of_nu h)

end FaithfulBorel.RigidKetonen.PierceStone.Attach

/-! ## From a measure on a perfect kernel to a uniform Boolean algebra -/
namespace FaithfulBorel.RigidKetonen.PierceStone

def Space.wholeChart (S : Space) : Chart := ⟨S,fun _ => True,S.whole⟩
def Space.asPiece (S : Space) (u : Attach.Clopens S) : S.wholeChart.Piece :=
  ⟨u.val,u.property,fun _ _ => trivial⟩

theorem Space.countableWhole (S : Space) (h : CountableIndex (Attach.Clopens S)) :
    CountableIndex S.wholeChart.Piece := by
  obtain ⟨g,hg⟩ := h
  refine ⟨fun n => S.asPiece (g n), fun p => ?_⟩
  obtain ⟨n,hn⟩ := hg ⟨p.region,p.cl⟩
  exact ⟨n,(congrArg S.asPiece hn).trans (Chart.Piece.ext (fun _ => Iff.rfl))⟩

namespace Attach.Realization
variable {K : Space} {r : K.Point → Option Nat} (R : Realization K r)

def kernelPt (x : K.Point) : R.X.wholeChart.KernelPt :=
  ⟨R.includeCore x,trivial,(R.kernel_iff _).mpr ⟨x,rfl⟩⟩

noncomputable def recover (p : R.X.wholeChart.KernelPt) : K.Point :=
  ((R.kernel_iff p.val).mp p.property.2).choose

theorem include_recover (p) : R.includeCore (R.recover p)=p.val :=
  ((R.kernel_iff p.val).mp p.property.2).choose_spec

theorem recover_include (x) : R.recover (R.kernelPt x) = x := R.injective (R.include_recover _)

theorem bounded (perfect : Attach.NoIsolated K) : R.X.wholeChart.Bounded := by
  intro z _ kz
  obtain ⟨p,rfl⟩ := (R.kernel_iff z).mp kz
  refine ⟨kz,fun u hu hz => ?_⟩
  obtain ⟨q,ne,uq⟩ := perfect p _ (R.preimage_clopen u hu) hz
  exact ⟨R.includeCore q,fun e => ne (R.injective e),uq,(R.kernel_iff _).mpr ⟨q,rfl⟩⟩

private noncomputable def transport {L : Space} {s : L.Point → Option Nat} (S : Realization L s)
    (e : Collapse.Iso K.wholeChart.algebra L.wholeChart.algebra) (p : R.X.wholeChart.KernelPt) :
    S.X.wholeChart.KernelPt :=
  S.kernelPt (Chart.pointMap e ⟨R.recover p,trivial⟩).val

private theorem transport_image {L : Space} {s : L.Point → Option Nat} (S : Realization L s)
    (e : Collapse.Iso K.wholeChart.algebra L.wholeChart.algebra) (a : R.X.wholeChart.Piece) :
    ∃ b : S.X.wholeChart.Piece, ∀ p : R.X.wholeChart.KernelPt,
      a.region p.val ↔ b.region (R.transport S e p).val := by
  let u := K.asPiece ⟨_,R.preimage_clopen a.region a.cl⟩
  obtain ⟨v,hv,matchV⟩ := S.extend_clopen (e.toFun u).region (e.toFun u).cl
  refine ⟨S.X.asPiece ⟨v,hv⟩,fun p => ?_⟩
  let x : K.wholeChart.Pt := ⟨R.recover p,trivial⟩
  have hx : a.region p.val ↔ u.region x.val := Iff.of_eq (congrArg a.region (R.include_recover p).symm)
  exact hx.trans ((Chart.pointMap_mem e x u).symm.trans (matchV _).symm)

/-- Transport a rank-preserving kernel isomorphism through two instances
of the attachment construction. -/
noncomputable def kernelMap {L : Space} {s : L.Point → Option Nat} (S : Realization L s)
    (e : Collapse.Iso K.wholeChart.algebra L.wholeChart.algebra)
    (ranks : ∀ x : K.wholeChart.Pt, r x.val = s (Chart.pointMap e x).val) :
    KernelMap R.X.wholeChart S.X.wholeChart where
  toFun := R.transport S e
  invFun := S.transport R e.symm
  left p := by
    apply Subtype.ext
    let x : K.wholeChart.Pt := ⟨R.recover p,trivial⟩
    change R.includeCore (Chart.pointMap e.symm ⟨S.recover (S.kernelPt (Chart.pointMap e x).val),trivial⟩).val = _
    erw [S.recover_include]
    exact (congrArg (fun z : K.wholeChart.Pt => R.includeCore z.val) (Chart.point_left e x)).trans (R.include_recover p)
  right p := by
    apply Subtype.ext
    let x : L.wholeChart.Pt := ⟨S.recover p,trivial⟩
    change S.includeCore (Chart.pointMap e ⟨R.recover (R.kernelPt (Chart.pointMap e.symm x).val),trivial⟩).val = _
    erw [R.recover_include]
    exact (congrArg (fun z : L.wholeChart.Pt => S.includeCore z.val) (Chart.point_right e x)).trans (S.include_recover p)
  image_clopen := R.transport_image S e
  preimage_clopen := S.transport_image R e.symm
  rank_eq p := by
    let x : K.wholeChart.Pt := ⟨R.recover p,trivial⟩
    have eq := R.rank_eq x.val
    change R.X.rank _ (R.includeCore (R.recover p)) = _ at eq
    rw [R.include_recover] at eq
    exact eq.trans ((ranks x).trans (S.rank_eq _).symm)

end Attach.Realization

namespace HeightValuation
variable {C D : Chart} (V : HeightValuation C) (W : HeightValuation D)

theorem rank_iso (e : Collapse.Iso C.algebra D.algebra)
    (h : ∀ u, V.height u=W.height (e.toFun u)) (x : C.Pt) :
    V.rank x.val = W.rank (Chart.pointMap e x).val := by
  apply Height.ext
  intro k
  rw [V.rank_bound,W.rank_bound]
  constructor
  · rintro ⟨u,ux,hu⟩
    rw [h] at hu
    exact ⟨e.toFun u,(Chart.pointMap_mem e x u).mpr ux,hu⟩
  · rintro ⟨v,vy,hv⟩
    have e' := e.right v
    refine ⟨e.invFun v,(Chart.pointMap_mem e x _).mp (e'.symm ▸ vy),?_⟩
    erw [h,e']; exact hv

end HeightValuation

namespace Measure
variable {K L : Space} {M : Type} [Add M] [Zero M] (μ : Measure K.wholeChart M)
variable (t : M → DoubleTrace) (tz : t 0=.identity) (ta : ∀ x y,t (x+y)=DoubleTrace.plus (t x) (t y))

/-- Construct a uniform space from a measure, using the ranks of clopen
neighborhoods. Its computed Cantor–Bendixson height is the height of the
trace of the total measure, for arbitrary total label (including zero). -/
theorem uniform_space (count : CountableIndex (Attach.Clopens K)) (perfect : Attach.NoIsolated K) :
    ∃ R : Attach.Realization K (μ.heightValuation t tz ta).rank, R.X.wholeChart.Bounded ∧
      R.X.nu (fun _ => True) = DoubleTrace.height (t (μ.label K.wholeChart.full)) := by
  let V := μ.heightValuation t tz ta
  have up : Attach.Upper K V.rank := by
    intro n
    have eq : (fun x => K.wholeChart.support x ∧ ¬ Height.AtMost (V.rank x) n) =
        (fun x => ¬ Height.AtMost (V.rank x) n) := funext (fun _ => true_and _)
    exact eq ▸ V.closed_superlevel n
  obtain ⟨R⟩ := Attach.uniform_realization K count perfect V.rank up
  refine ⟨R,R.bounded perfect,R.uniform.trans ?_⟩
  change R.X.lambda (fun _ => True) = V.height K.wholeChart.full
  apply Height.ext
  intro n
  rw [R.X.lambda_rank_bound R.X.whole,V.height_bound_iff]
  constructor
  · intro h p _
    rw [← R.rank_eq p]
    exact h _ trivial (R.kernelPt p).property.2
  · intro h p _ kp
    obtain ⟨x,rfl⟩ := (R.kernel_iff _).mp kp
    rw [R.rank_eq]; exact h _ trivial

/-- Equal total labels for two splitting measures give isomorphic uniform
Boolean algebras, via the measure-preserving clopen isomorphism and §1.10. -/
theorem represented_iso (ν : Measure L.wholeChart M) (hμ : μ.Splits) (hν : ν.Splits)
    (cK : CountableIndex (Attach.Clopens K)) (cL : CountableIndex (Attach.Clopens L))
    (eq : μ.label K.wholeChart.full = ν.label L.wholeChart.full)
    (R : Attach.Realization K (μ.heightValuation t tz ta).rank)
    (S : Attach.Realization L (ν.heightValuation t tz ta).rank) :
    Isomorphic R.X.wholeChart.algebra S.X.wholeChart.algebra := by
  obtain ⟨e,keep⟩ := μ.isomorphic ν hμ hν (K.countableWhole cK) (L.countableWhole cL) eq
  let ranks := (μ.heightValuation t tz ta).rank_iso (ν.heightValuation t tz ta) e
    (fun u => congrArg (fun a => DoubleTrace.height (t a)) (keep u))
  exact UniformClassification.isomorphic (R.kernelMap S e ranks)
    (R.X.countableWhole R.countable) (S.X.countableWhole S.countable) R.uniform S.uniform

end Measure
end FaithfulBorel.RigidKetonen.PierceStone
end

/-! ## Source module PierceB -/
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! Countability in Pierce 2.9.1 (pp. 821–822) and in the explicit
    construction in 2.10.3 (p. 823). Only the finitely many coordinates
    before an agreement bound and the value at ω must be remembered. -/
namespace FaithfulBorel.RigidKetonen.PiercePartitions

open DoubleTrace SpecialSplit

def CountableSet {A : Type} (s : A → Prop) : Prop :=
  ∃ code : A → Nat, ∀ x y, s x → s y → code x = code y → x=y

private def optionCode : Option Nat → Nat
  | none => 0
  | some n => n+1

private theorem option_inj {x y} (h : optionCode x = optionCode y) : x = y := by
  cases x <;> cases y <;> simp_all [optionCode]

private def prefixCode (f : Nat → Option Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pairCode (prefixCode f n) (optionCode (f n))

private theorem prefix_inj (f g : Nat → Option Nat) (n : Nat)
    (h : prefixCode f n = prefixCode g n) : ∀ k, k < n → f k=g k := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hp,hl⟩ := pairCode_injective h
    intro k hk
    by_cases e : k=n
    · subst k; exact option_inj hl
    · exact ih hp k (by omega)

private def endCode : DoubleTrace → Nat
  | .identity => 0
  | .values f => optionCode (f none) + 1

private theorem representative (q : Germ) : ∃ x, germ x=q :=
  Quotient.inductionOn q (fun x => ⟨x,rfl⟩)

private theorem agrees (x : DoubleTrace) :
    ∃ n, ∀ k ≥ n, x.atNat k = (representative (germ x)).choose.atNat k := by
  exact Quotient.exact (representative (germ x)).choose_spec.symm

noncomputable def fiberCode (x : DoubleTrace) : Nat :=
  let n := (agrees x).choose
  pairCode n (pairCode (endCode x) (prefixCode x.atNat n))

theorem fiberCode_injective {x y : DoubleTrace} (hg : germ x=germ y)
    (hc : fiberCode x = fiberCode y) : x=y := by
  let n := (agrees x).choose
  let m := (agrees y).choose
  obtain ⟨hn,hpair⟩ := pairCode_injective hc
  obtain ⟨he,hprefix⟩ := pairCode_injective hpair
  have hnm : n=m := hn
  have same (k : Nat) : x.atNat k=y.atNat k := by
    by_cases hk : k<n
    · exact prefix_inj _ _ n (hprefix.trans (congrArg (prefixCode y.atNat) hnm.symm)) k hk
    · have hx := (agrees x).choose_spec k (show n ≤ k by omega)
      have hy := (agrees y).choose_spec k (show m ≤ k by omega)
      rw [hg] at hx
      exact hx.trans hy.symm
  cases x with
  | identity => cases y with
    | identity => rfl
    | values g => simp [endCode] at he
  | values f =>
    cases y with
    | identity => simp [endCode] at he
    | values g =>
      apply congrArg DoubleTrace.values
      funext k
      cases k with
      | none => exact option_inj (Nat.succ.inj he)
      | some k => exact same k

theorem germ_fiber_countable (q : Germ) : CountableSet (fun x => germ x = q) :=
  ⟨fiberCode, fun _ _ hx hy hc => fiberCode_injective (hx.trans hy.symm) hc⟩

private def wordCode (code : A → Nat) : List A → Nat
  | [] => 0
  | x::xs => pairCode (code x) (wordCode code xs) + 1

private theorem code_eq {A B : Type} {code : A → Nat} {π : A → B}
    (inj : ∀ x y, π x=π y → code x=code y → x=y)
    (xs ys : List A) (hg : xs.map π = ys.map π) (hc : wordCode code xs=wordCode code ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hg
    | cons y ys =>
      obtain ⟨hhead,htail⟩ := pairCode_injective (Nat.succ.inj hc)
      obtain ⟨he,ht⟩ := List.cons.inj hg
      rw [inj _ _ he hhead,ih ys ht htail]

theorem preimage_words_countable {A B : Type} (π : A → B) (target : List B → Prop)
    (count : CountableSet target) (fiber : ∀ q, CountableSet (fun x => π x=q)) :
    CountableSet (fun xs : List A => target (xs.map π)) := by
  classical
  obtain ⟨qc,qinj⟩ := count
  let code (x : A) := (fiber (π x)).choose x
  have inj x y (h : π x=π y) (he : code x=code y) : x=y := by
    unfold code at he
    rw [← h] at he
    exact (fiber (π x)).choose_spec x y rfl h.symm he
  refine ⟨fun xs => pairCode (qc (xs.map π)) (wordCode code xs), ?_⟩
  intro xs ys hx hy h
  obtain ⟨hq,hc⟩ := pairCode_injective h
  exact code_eq inj xs ys (qinj _ _ hx hy hq) hc

theorem pull_countable (target : List Germ → Prop) (count : CountableSet target) (t : DoubleTrace) :
    CountableSet (PartitionLift.pull germ wordTotal Admissible target t) := by
  obtain ⟨c,hc⟩ := preimage_words_countable germ target count germ_fiber_countable
  exact ⟨c,fun x y hx hy he => hc x y hx.1 hy.1 he⟩

end FaithfulBorel.RigidKetonen.PiercePartitions

namespace FaithfulBorel.RigidKetonen.PiercePartitions

open DecompositionProfiles DoubleTrace

variable {A B : Type} [Add A] [Zero A] [MonoidLaws A] [Add B] [Zero B] [MonoidLaws B]

/-- Empty buckets permit inserted zeros. Reordering the input and then
    summing each bucket is the collection operation on finite partitions. -/
def Coarsens {A : Type} [Add A] [Zero A] (xs ys : List A) : Prop :=
  ∃ bins : List (List A), bins.flatten.Perm xs ∧ bins.map total = ys

theorem sum_append (xs ys : List A) : total (xs++ys)=total xs+total ys := by
  induction xs with
  | nil => exact (MonoidLaws.zero_add _).symm
  | cons a as ih => exact (congrArg (a+·) ih).trans (MonoidLaws.add_assoc _ _ _).symm

local instance : Std.Associative (α := A) (·+·) := ⟨MonoidLaws.add_assoc⟩
local instance : Std.Commutative (α := A) (·+·) := ⟨MonoidLaws.add_comm⟩

private theorem sum_perm {xs ys : List A} (h : xs.Perm ys) : total xs=total ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (x+·) ih
  | swap x y w => change y+(x+total w)=x+(y+total w); ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

private theorem sum_flatten (bins : List (List A)) : total bins.flatten=total (bins.map total) := by
  induction bins with
  | nil => rfl
  | cons b bs ih => exact (sum_append b bs.flatten).trans (congrArg (total b+·) ih)

theorem Coarsens.sum {xs ys : List A} (h : Coarsens xs ys) : total xs=total ys := by
  obtain ⟨bins,hp,rfl⟩ := h
  exact (sum_perm hp).symm.trans (sum_flatten bins)

omit [MonoidLaws A] [MonoidLaws B] in
theorem map_sum (f : A → B) (fz : f 0=0) (fa : ∀ a b, f (a+b)=f a+f b)
    (xs : List A) : f (total xs)=total (xs.map f) := by
  induction xs with
  | nil => exact fz
  | cons a as ih => exact (fa _ _).trans (congrArg (f a+·) ih)

omit [MonoidLaws A] [MonoidLaws B] in
theorem Coarsens.map (f : A → B) (fz : f 0=0) (fa : ∀ a b, f (a+b)=f a+f b)
    {xs ys : List A} (h : Coarsens xs ys) : Coarsens (xs.map f) (ys.map f) := by
  obtain ⟨bins,hp,rfl⟩ := h
  refine ⟨bins.map (List.map f), by simpa only [List.map_flatten] using hp.map f, ?_⟩
  simp only [List.map_map, Function.comp_def, map_sum f fz fa]

/-- A flattened rectangular matrix, in row-major order, witnesses the
    precise common refinement required in Δ (rather than just equal totals). -/
structure MatrixWitness {A : Type} [Add A] [Zero A] (P : List A → Prop)
    (xs ys : List A) where
  cell : Fin xs.length → Fin ys.length → A
  rows : ∀ i, total (List.ofFn (cell i)) = xs.get i
  cols : ∀ j, total (List.ofFn (fun i => cell i j)) = ys.get j
  accepted : P ((List.ofFn (fun i => List.ofFn (cell i))).flatten)

/-- The finite-partition conditions for the derived monoid. Collection
    permits arbitrary padding with zero, so one nonempty word already gives
    words of arbitrarily many distinct lengths. -/
structure DerivedConditions (A : Type) [Add A] [Zero A] (P : List A → Prop) : Prop where
  inhabited : ∃ xs, P xs
  nonemptyWords : ∀ xs, P xs → xs ≠ []
  countable : CountableSet P
  collect : ∀ xs ys, P xs → ys ≠ [] → Coarsens xs ys → P ys
  refine : ∀ xs ys, P xs → P ys → Nonempty (MatrixWitness P xs ys)
  split : ∀ a tail, P (a::tail) → a ≠ 0 →
    ∃ b c, b ≠ 0 ∧ c ≠ 0 ∧ b+c=a ∧ P (b::c::tail)

abbrev project₀ (x : LevelZero) : Germ := germ x.val

/-- Pierce's formula on the genuine subtype of admissible traces. -/
def levelPull (P : List Germ → Prop) (t : LevelZero) (xs : List LevelZero) : Prop :=
  P (xs.map project₀) ∧ total xs=t

theorem pull_collected {P : List Germ → Prop} (D : DerivedConditions Germ P) (t : LevelZero)
    {xs ys : List LevelZero} (h : levelPull P t xs) (hn : ys ≠ []) (grp : Coarsens xs ys) :
    levelPull P t ys :=
  ⟨D.collect _ _ h.1 (fun eq => hn (List.map_eq_nil_iff.mp eq)) (grp.map project₀ rfl (fun _ _ => germ_add _ _)),
    grp.sum.symm.trans h.2⟩

theorem pull_saturated {P : List Germ → Prop} {t : LevelZero} {xs ys : List LevelZero}
    (hx : levelPull P t xs) (hg : ys.map project₀=xs.map project₀) (hs : total ys=total xs) :
    levelPull P t ys := ⟨hg.symm ▸ hx.1,hs.trans hx.2⟩

/-- Use ordinary splitting downstairs and prescribe two representatives
    whose sum equals the chosen original coordinate. -/
theorem pull_strong_split {P : List Germ → Prop} (D : DerivedConditions Germ P)
    (domain : ∀ qs, P qs → ∀ q ∈ qs, ∃ u : LevelZero, project₀ u=q)
    {t a : LevelZero} {tail : List LevelZero} (hx : levelPull P t (a::tail))
    (ha : project₀ a ≠ 0) :
    ∃ b c, project₀ b ≠ 0 ∧ project₀ c ≠ 0 ∧ b+c=a ∧ levelPull P t (b::c::tail) := by
  obtain ⟨u,v,hu,hv,he,hq⟩ := D.split (project₀ a) (tail.map project₀) hx.1 ha
  obtain ⟨r,hr⟩ := domain _ hq u (by simp)
  obtain ⟨s,hs⟩ := domain _ hq v (by simp)
  obtain ⟨b,c,hb,hc,bc⟩ := lift_binary a r s (by change project₀ a=project₀ r+project₀ s; rw [hr,hs,he])
  have hb' := hb.trans hr
  have hc' := hc.trans hs
  refine ⟨b,c,fun h => hu (hb'.symm.trans h),fun h => hv (hc'.symm.trans h),bc,?_,?_⟩
  · change P (project₀ b :: project₀ c :: tail.map project₀)
    rw [show project₀ b=u from hb',show project₀ c=v from hc']
    exact hq
  · exact (MonoidLaws.add_assoc b c (total tail)).symm.trans ((congrArg (·+total tail) bc).trans hx.2)

def zeroFunction : LevelZero :=
  ⟨.values (fun _ => some 0), Or.inl ⟨0,fun _ _ => rfl⟩⟩

theorem zeroFunction_ne : zeroFunction ≠ 0 := by
  intro he
  exact DoubleTrace.noConfusion (congrArg Subtype.val he)

theorem zeroFunction_add {x : LevelZero} (h : x ≠ 0) : zeroFunction+x=x := by
  rcases x with ⟨x,hx⟩
  cases x with
  | identity => exact False.elim (h rfl)
  | values f =>
    apply Subtype.ext
    apply congrArg values
    funext k
    change sumAt (some 0) (f k) = f k
    cases f k <;> simp [sumAt]

/-- Even a nonzero finite-support component splits: the constant zero
    function is distinct from the adjoined identity and adds no coordinates. -/
theorem pull_split {P : List Germ → Prop} (D : DerivedConditions Germ P)
    {t a : LevelZero} {tail : List LevelZero} (hx : levelPull P t (a::tail)) (ha : a ≠ 0) :
    ∃ b c, b ≠ 0 ∧ c ≠ 0 ∧ b+c=a ∧ levelPull P t (b::c::tail) := by
  have he : project₀ zeroFunction = 0 := germ_of_finite ⟨0,fun _ _ => rfl⟩
  let qs := (a::tail).map project₀
  have hgrp : Coarsens qs (0::qs) := by
    let bins := [] :: qs.map (fun q => [q])
    refine ⟨bins, ?_, ?_⟩
    · have hf : (qs.map (fun q => [q])).flatten = qs := by
        induction qs with | nil => rfl | cons q qs ih => simp [ih]
      simp [bins,hf]
    · change 0 :: (qs.map (fun q => [q])).map total = 0::qs
      simp [List.map_map, Function.comp_def,total,MonoidLaws.add_zero]
  have hab : P (0::qs) := D.collect _ _ hx.1 (by simp) hgrp
  refine ⟨zeroFunction,a,zeroFunction_ne,ha,zeroFunction_add ha,?_,?_⟩
  · change P (project₀ zeroFunction :: qs)
    rw [he]; exact hab
  · exact (MonoidLaws.add_assoc zeroFunction a (total tail)).symm.trans
      ((congrArg (·+total tail) (zeroFunction_add ha)).trans hx.2)

end FaithfulBorel.RigidKetonen.PiercePartitions

namespace FaithfulBorel.RigidKetonen.PiercePartitions

open DecompositionProfiles DoubleTrace

def vsum {A : Type} [Zero A] [Add A] {n : Nat} (v : Fin n → A) :=
  total (List.ofFn v)

@[simp] theorem vsum_nil {A : Type} [Zero A] [Add A] (v : Fin 0 → A) : vsum v=0 := by
  simp [vsum,List.ofFn_zero,total]

theorem vsum_cons {A : Type} [Zero A] [Add A] {n : Nat} (v : Fin (n+1) → A) :
    vsum v = v 0 + vsum (fun i => v i.succ) := by simp [vsum,List.ofFn_succ,total]

theorem vsum_map {A B : Type} [Zero A] [Add A] [Zero B] [Add B]
    (u : A → B) (uz : u 0=0) (ua : ∀ a b, u (a+b)=u a+u b)
    {n : Nat} (v : Fin n → A) : u (vsum v)=vsum (fun i => u (v i)) := by
  induction n with
  | zero => simpa using uz
  | succ n ih => rw [vsum_cons,vsum_cons,ua,ih]

theorem vsum_zero_iff {A : Type} [Zero A] [Add A] [MonoidLaws A] {n : Nat} (v : Fin n → A) :
    vsum v=0 ↔ ∀ i, v i=0 := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0,fun _ => vsum_nil _⟩
  | succ n ih =>
    rw [vsum_cons]
    constructor
    · intro h
      obtain ⟨hz,ht⟩ := MonoidLaws.conical _ _ h
      exact Fin.cases hz ((ih _).mp ht)
    · intro h
      rw [h 0,(ih _).mpr (fun i => h i.succ),MonoidLaws.add_zero]

private theorem split_vector {A : Type} [Zero A] [Add A] [MonoidLaws A] (refine : BinaryRefinement A)
    {n : Nat} (v : Fin n → A) (a b : A) (h : vsum v=a+b) :
    ∃ p q : Fin n → A, vsum p=a ∧ vsum q=b ∧ ∀ j, p j+q j=v j := by
  induction n generalizing a b with
  | zero =>
    have hz := MonoidLaws.conical a b (h.symm.trans (vsum_nil _))
    exact ⟨Fin.elim0,Fin.elim0,(vsum_nil _).trans hz.1.symm,(vsum_nil _).trans hz.2.symm,fun i => i.elim0⟩
  | succ n ih =>
    rw [vsum_cons] at h
    obtain ⟨aa,at',ba,bt,ha,hb,hhead,htail⟩ := refine _ _ _ _ h.symm
    obtain ⟨p,q,hp,hq,hparts⟩ := ih (fun j => v j.succ) at' bt htail
    refine ⟨Fin.cases aa p, Fin.cases ba q,?_,?_,?_⟩
    · rw [vsum_cons]; simpa only [Fin.cases_zero,Fin.cases_succ,hp] using ha.symm
    · rw [vsum_cons]; simpa only [Fin.cases_zero,Fin.cases_succ,hq] using hb.symm
    · exact Fin.cases hhead.symm hparts

/-- A rectangular common refinement is obtained by splitting off one row at
    a time, using binary refinement against the current column vector. -/
theorem rectangular {A : Type} [Zero A] [Add A] [MonoidLaws A] (R : BinaryRefinement A)
    {n m : Nat} (rows : Fin n → A) (cols : Fin m → A) (eq : vsum rows=vsum cols) :
    ∃ cells : Fin n → Fin m → A, (∀ i, vsum (cells i)=rows i) ∧
      ∀ j, vsum (fun i => cells i j)=cols j := by
  induction n generalizing cols with
  | zero =>
    have hc := (vsum_zero_iff cols).1 (eq.symm.trans (vsum_nil _))
    exact ⟨Fin.elim0,fun i => i.elim0,fun j => (vsum_nil _).trans (hc j).symm⟩
  | succ n ih =>
    rw [vsum_cons] at eq
    obtain ⟨p,q,hp,hq,hparts⟩ := split_vector R cols _ _ eq.symm
    obtain ⟨rs,hrs,hcs⟩ := ih (fun i => rows i.succ) q hq.symm
    refine ⟨Fin.cases p rs,Fin.cases hp hrs,fun j => ?_⟩
    rw [vsum_cons]
    simpa only [Fin.cases_zero,Fin.cases_succ,hcs] using hparts j

namespace OmegaCard
-- The additive monoid ω+1, with none denoting infinity.
instance : Zero (Option Nat) := ⟨some 0⟩
instance : Add (Option Nat) := ⟨sumAt⟩
instance : MonoidLaws (Option Nat) where
  zero_add x := by change sumAt (some 0) x=x; cases x <;> simp [sumAt]
  add_zero x := by cases x <;> rfl
  add_comm x y := by cases x <;> cases y <;> first | rfl | change some (_ + _) = some (_ + _); rw [Nat.add_comm]
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> first | rfl | apply congrArg some; apply Nat.add_assoc
  conical x y h := by
    change sumAt x y=some 0 at h
    change x=some 0 ∧ y=some 0
    cases x <;> cases y <;> simp_all [sumAt]

/-- The transportation part of Pierce 2.8.1 on ω+1. With an infinite
    margin on each side put infinity at their intersection; the all-finite
    case is an ordinary matrix of natural numbers. -/
theorem binary : BinaryRefinement (Option Nat) := by
  intro a b c d h
  have bInf (x y : Option Nat) : ∃ p q r s : Option Nat,
      x=p+q ∧ none=r+s ∧ y=p+r ∧ none=q+s :=
    ⟨0,x,y,none,(MonoidLaws.zero_add _).symm,by cases y <;> rfl,
      (MonoidLaws.zero_add _).symm,by cases x <;> rfl⟩
  have swapRows {a b c d : Option Nat} : (∃ p q r s : Option Nat, b=p+q ∧ a=r+s ∧ c=p+r ∧ d=q+s) →
      ∃ p q r s : Option Nat,a=p+q ∧ b=r+s ∧ c=p+r ∧ d=q+s := by
    rintro ⟨p,q,r,s,hb,ha,hc,hd⟩
    exact ⟨r,s,p,q,ha,hb,hc.trans (MonoidLaws.add_comm _ _),hd.trans (MonoidLaws.add_comm _ _)⟩
  have swapCols {a b c d : Option Nat} : (∃ p q r s : Option Nat, a=p+q ∧ b=r+s ∧ d=p+r ∧ c=q+s) →
      ∃ p q r s : Option Nat,a=p+q ∧ b=r+s ∧ c=p+r ∧ d=q+s := by
    rintro ⟨p,q,r,s,ha,hb,hd,hc⟩
    exact ⟨q,p,s,r,ha.trans (MonoidLaws.add_comm _ _),hb.trans (MonoidLaws.add_comm _ _),hc,hd⟩
  change sumAt a b = sumAt c d at h
  cases a <;> cases b <;> cases c <;> cases d <;> first
    | exact bInf _ _
    | exact swapRows (bInf _ _)
    | exact swapCols (bInf _ _)
    | exact swapRows (swapCols (bInf _ _))
    | contradiction
    | skip
  rename_i a b c d
  have hs : a+b=c+d := Option.some.inj h
  refine ⟨some (min a c),some (a-min a c),some (c-min a c),some (b-(c-min a c)),?_⟩
  change some a=some _ ∧ some b=some _ ∧ some c=some _ ∧ some d=some _
  simp only [Option.some.injEq]
  omega

end OmegaCard
end FaithfulBorel.RigidKetonen.PiercePartitions

namespace FaithfulBorel.RigidKetonen.PiercePartitions

open DoubleTrace DecompositionProfiles

/-- Include the last coordinate (none) in pointwise evaluation. -/
def point (x : LevelZero) (k : Option Nat) : Option Nat :=
  match x.val with
  | .identity => some 0
  | .values f => f k

private theorem point_add (k) (a b : LevelZero) : point (a+b) k = point a k + point b k := by
  rcases a with ⟨a,ha⟩; rcases b with ⟨b,hb⟩
  cases a with
  | identity =>
    cases b with
    | identity => rfl
    | values g => exact (MonoidLaws.zero_add (g k)).symm
  | values f =>
    cases b with
    | identity => exact (MonoidLaws.add_zero _).symm
    | values g => rfl

private theorem point_nat (x : LevelZero) (k : Nat) : point x (some k) = x.val.atNat k := by
  rcases x with ⟨x,hx⟩; cases x <;> rfl

private theorem point_ext {x y : LevelZero} (hz : x=0 ↔ y=0)
    (h : ∀ k, point x k = point y k) : x=y := by
  rcases x with ⟨x,hx⟩; rcases y with ⟨y,hy⟩
  cases x with
  | identity => exact (hz.mp rfl).symm
  | values f =>
    cases y with
    | identity => exact hz.mpr rfl
    | values g => exact Subtype.ext (congrArg values (funext h))

private theorem at_omega_or_finite (x : LevelZero) : point x none = none ∨ project₀ x=0 := by
  rcases x with ⟨x,hx⟩
  cases x with
  | identity => exact Or.inr rfl
  | values f =>
    rcases hx with hf | ⟨hi,_⟩ | ⟨hi,_⟩
    · exact Or.inr (germ_of_finite hf)
    · exact Or.inl hi
    · exact Or.inl hi

private theorem patch_valid (a : LevelZero) (f : Option Nat → Option Nat)
    (tail : ∃ n, ∀ k ≥ n, f (some k)=point a (some k))
    (tip : project₀ a=0 ∨ f none=none) : (values f).Admissible := by
  obtain ⟨n,hn⟩ := tail
  by_cases hf : project₀ a=0
  · obtain ⟨m,hm⟩ := Quotient.exact (show germ a.val=germ identity from hf)
    exact Or.inl ⟨max n m,fun k hk => (hn k (by omega)).trans
      ((point_nat a k).trans (hm k (by omega)))⟩
  have htip := tip.resolve_left hf
  rcases a with ⟨a,ha⟩
  cases a with
  | identity => exact False.elim (hf rfl)
  | values g =>
    rcases ha with hg | ⟨_,m,hm⟩ | ⟨_,grow⟩
    · exact False.elim (hf (germ_of_finite hg))
    · exact Or.inr (Or.inl ⟨htip,max n m,fun k hk => (hn k (by omega)).trans (hm k (by omega))⟩)
    · refine Or.inr (Or.inr ⟨htip,fun b => ?_⟩)
      obtain ⟨m,hm⟩ := grow b
      exact ⟨max n m,fun k hk => by rw [hn k (by omega)]; exact hm k (by omega)⟩

private theorem common_cut {n : Nat} (P : Fin n → Nat → Prop)
    (each : ∀ i, ∃ n, ∀ k ≥ n, P i k) : ∃ m, ∀ k ≥ m, ∀ i, P i k := by
  induction n with
  | zero => exact ⟨0,fun _ _ i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := each 0
    obtain ⟨b,hb⟩ := ih (fun i => P i.succ) (fun i => each i.succ)
    exact ⟨max a b,fun k hk => Fin.cases (ha k (by omega)) (hb k (by omega))⟩

private theorem eval_sum {n} (v : Fin n → LevelZero) (k) :
    point (vsum v) k = vsum (fun i => point (v i) k) :=
  vsum_map (fun x : LevelZero => point x k) rfl (point_add k) v

private theorem germ_sum {n} (v : Fin n → LevelZero) :
    project₀ (vsum v) = vsum (fun i => project₀ (v i)) :=
  vsum_map project₀ rfl (fun _ _ => rfl) v

private theorem eventually_col {n m : Nat} (r : Fin n → LevelZero) (rep : Fin n → Fin m → LevelZero)
    (hr : ∀ i, vsum (fun j => project₀ (rep i j))=project₀ (r i)) :
    ∃ b, ∀ k ≥ b, ∀ i, vsum (fun j => point (rep i j) (some k)) = point (r i) (some k) := by
  apply common_cut
  intro i
  obtain ⟨b,hb⟩ := Quotient.exact (show germ (vsum (rep i)).val = germ (r i).val from (germ_sum _).trans (hr i))
  exact ⟨b,fun k hk => (eval_sum _ _).symm.trans
    ((point_nat _ _).trans ((hb k hk).trans (point_nat _ _).symm))⟩

private theorem sum_inf {n : Nat} (v : Fin n → Option Nat) (j : Fin n) (hj : v j=none) :
    vsum v=none := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [vsum_cons]
    revert hj
    refine Fin.cases ?_ (fun j => ?_) j
    · intro h; rw [h]; rfl
    · intro h; rw [ih _ j h]; cases v 0 <;> rfl

/-- At ω give infinite mass to every intersection of two infinite margins.
    Changing entries at such intersections preserves all row and column sums. -/
private theorem promote {n} (v : Fin n → Option Nat) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i, p i → vsum v=none) :
    vsum (fun i => if p i then none else v i) = vsum v := by
  by_cases h : ∃ i, p i
  · obtain ⟨i,hi⟩ := h
    exact (sum_inf _ i (if_pos hi)).trans (hp i hi).symm
  · have identical : (fun i => if p i then none else v i)=v := by
      funext i; exact if_neg (fun hh => h ⟨i,hh⟩)
    rw [identical]

/-- Pierce 2.10.1 (pp. 822–823). Lift the prescribed germ matrix while
    retaining both exact margins. Zero margins and the distinct constant
    zero function are allowed as required in the proof of 2.10.3. -/
theorem prescribed_matrix {n m : Nat} (r : Fin n → LevelZero) (c : Fin m → LevelZero)
    (same : vsum r = vsum c) (rep : Fin n → Fin m → LevelZero)
    (hr : ∀ i, vsum (fun j => project₀ (rep i j))=project₀ (r i))
    (hc : ∀ j, vsum (fun i => project₀ (rep i j))=project₀ (c j)) :
    ∃ u : Fin n → Fin m → LevelZero, (∀ i j, project₀ (u i j)=project₀ (rep i j)) ∧
      (∀ i, vsum (u i)=r i) ∧ ∀ j, vsum (fun i => u i j)=c j := by
  classical
  obtain ⟨nr,hrn⟩ := eventually_col r rep hr
  obtain ⟨nc,hcn⟩ := eventually_col c (fun j i => rep i j) hc
  let cut := max nr nc
  have fits (k : Option Nat) := rectangular OmegaCard.binary (fun i => point (r i) k)
    (fun j => point (c j) k) ((eval_sum r k).symm.trans ((congrArg (fun x => point x k) same).trans (eval_sum c k)))
  let actual k := (fits k).choose
  let tip i j := point (r i) none=none ∧ point (c j) none=none
  let f (i : Fin n) (j : Fin m) : Option Nat → Option Nat
    | none => if tip i j then none else actual none i j
    | some k => if cut ≤ k then point (rep i j) (some k) else actual (some k) i j
  have row (i k) : vsum (fun j => f i j k) = point (r i) k := by
    cases k with
    | none =>
      have he := (fits none).choose_spec.1 i
      exact (promote (actual none i) (tip i) (fun j h => he.trans h.1)).trans he
    | some k =>
      by_cases hk : cut ≤ k
      · simpa only [f,if_pos hk] using hrn k (Nat.le_trans (Nat.le_max_left _ _) hk) i
      · simpa only [f,if_neg hk,actual] using (fits (some k)).choose_spec.1 i
  have col (j k) : vsum (fun i => f i j k) = point (c j) k := by
    cases k with
    | none =>
      have he := (fits none).choose_spec.2 j
      exact (promote (fun i => actual none i j) (fun i => tip i j) (fun i h => he.trans h.2)).trans he
    | some k =>
      by_cases hk : cut ≤ k
      · simpa only [f,if_pos hk] using hcn k (Nat.le_trans (Nat.le_max_right _ _) hk) j
      · simpa only [f,if_neg hk,actual] using (fits (some k)).choose_spec.2 j
  have germRow (i j) (h : project₀ (r i)=0) : project₀ (rep i j)=0 :=
    (vsum_zero_iff _).mp ((hr i).trans h) j
  have germCol (i j) (h : project₀ (c j)=0) : project₀ (rep i j)=0 :=
    (vsum_zero_iff _).mp ((hc j).trans h) i
  have ok (i j) : (values (f i j)).Admissible := by
    refine patch_valid (rep i j) _ ⟨cut,fun k hk => if_pos hk⟩ ?_
    rcases at_omega_or_finite (r i) with ri | ri
    · rcases at_omega_or_finite (c j) with cj | cj
      · exact Or.inr (if_pos ⟨ri,cj⟩)
      · exact Or.inl (germCol i j cj)
    · exact Or.inl (germRow i j ri)
  let dead i j := r i = 0 ∨ c j = 0
  let u i j : LevelZero := if dead i j then 0 else ⟨values (f i j),ok i j⟩
  have dead_iff (i j) : u i j=0 ↔ dead i j := by
    by_cases h : dead i j
    · simp [u,h]
    · have hne : (⟨values (f i j),ok i j⟩ : LevelZero) ≠ 0 := fun he =>
        DoubleTrace.noConfusion (congrArg Subtype.val he)
      simp [u,h,hne]
  have eval_u (i j k) : point (u i j) k = f i j k := by
    by_cases d : dead i j
    · have hz : f i j k=some 0 := by
        rcases d with ri | cj
        · exact (vsum_zero_iff _).mp ((row i k).trans (by rw [ri]; rfl)) j
        · exact (vsum_zero_iff _).mp ((col j k).trans (by rw [cj]; rfl)) i
      exact ((congrArg (fun x => point x k) ((dead_iff i j).mpr d)).trans hz.symm)
    · simp [u,d,point]
  refine ⟨u,fun i j => ?_,fun i => point_ext ?_ (fun k => ?_),fun j => point_ext ?_ (fun k => ?_)⟩
  · by_cases d : dead i j
    · have h := (dead_iff i j).mpr d
      rw [h]
      rcases d with ri | cj
      · exact (germRow i j (congrArg project₀ ri)).symm
      · exact (germCol i j (congrArg project₀ cj)).symm
    · apply Quotient.sound
      exact ⟨cut,fun k hk => by simp only [u,if_neg d,atNat,f,if_pos hk,point_nat]⟩
  · constructor
    · intro hz
      apply Classical.byContradiction; intro h
      have cz (j) : c j=0 := ((dead_iff i j).mp ((vsum_zero_iff _).mp hz j)).resolve_left h
      exact h ((vsum_zero_iff r).mp (same.trans ((vsum_zero_iff c).mpr cz)) i)
    · intro h; exact (vsum_zero_iff _).mpr (fun j => (dead_iff i j).mpr (Or.inl h))
  · rw [eval_sum]; simp only [eval_u]; exact row i k
  · constructor
    · intro hz
      apply Classical.byContradiction; intro h
      have rz (i) : r i=0 := ((dead_iff i j).mp ((vsum_zero_iff _).mp hz i)).resolve_right h
      exact h ((vsum_zero_iff c).mp (same.symm.trans ((vsum_zero_iff r).mpr rz)) j)
    · intro h; exact (vsum_zero_iff _).mpr (fun i => (dead_iff i j).mpr (Or.inr h))
  · rw [eval_sum]; simp only [eval_u]; exact col j k

end FaithfulBorel.RigidKetonen.PiercePartitions

namespace FaithfulBorel.RigidKetonen.PiercePartitions

open DecompositionProfiles DoubleTrace

theorem fn_map (f : A → B) {n : Nat} (a : Fin n → A) :
    (List.ofFn a).map f = List.ofFn (fun i => f (a i)) := by
  apply List.ext_getElem (by simp)
  intro k hk hl
  simp [List.getElem_map,List.getElem_ofFn]

theorem fn_get (xs : List A) : List.ofFn xs.get=xs := by
  apply List.ext_getElem (by simp)
  intro k hk hl
  simp [List.getElem_ofFn,List.get_eq_getElem]

theorem fn_mem {n : Nat} (a : Fin n → A) (i : Fin n) : a i ∈ List.ofFn a := by
  have h : i.val < (List.ofFn a).length := by simp [i.isLt]
  exact (List.getElem_ofFn h) ▸ List.getElem_mem h

theorem fn_cast {n m : Nat} (h : n=m) (f : Fin m → A) :
    List.ofFn (fun i => f (Fin.cast h i)) = List.ofFn f := by cases h; rfl

theorem fn_flat_cast {n m n' m' : Nat} (hn : n = n') (hm : m = m')
    (f : Fin n' → Fin m' → A) :
    (List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin m => f (Fin.cast hn i) (Fin.cast hm j)))).flatten =
      (List.ofFn (fun i => List.ofFn (f i))).flatten := by cases hn; cases hm; rfl

theorem flat_total {A : Type} [Add A] [Zero A] [MonoidLaws A] (bins : List (List A)) :
    total bins.flatten=total (bins.map total) :=
  (Coarsens.sum (show Coarsens bins.flatten (bins.map total) from ⟨bins,.refl _,rfl⟩))

/-- The common refinement condition in the proof of Proposition 2.10.3:
    lift the accepted downstairs matrix while fixing both sets of margins. -/
theorem pull_refines {P : List Germ → Prop} (D : DerivedConditions Germ P)
    (allowed : ∀ qs, P qs → ∀ q ∈ qs, ∃ z : LevelZero, project₀ z=q)
    {t : LevelZero} (xs ys : List LevelZero) (hx : levelPull P t xs) (hy : levelPull P t ys) :
    Nonempty (MatrixWitness (levelPull P t) xs ys) := by
  classical
  obtain ⟨W⟩ := D.refine (xs.map project₀) (ys.map project₀) hx.1 hy.1
  let hn : xs.length = (xs.map project₀).length := (List.length_map _).symm
  let hm : ys.length = (ys.map project₀).length := (List.length_map _).symm
  let c (i : Fin xs.length) (j : Fin ys.length) := W.cell (Fin.cast hn i) (Fin.cast hm j)
  have cf (i j) : ∃ z : LevelZero, project₀ z=c i j := by
    apply allowed _ W.accepted
    exact List.mem_flatten.mpr ⟨_,fn_mem _ (Fin.cast hn i),fn_mem _ (Fin.cast hm j)⟩
  let rep i j := (cf i j).choose
  have hrep (i j) : project₀ (rep i j)=c i j := (cf i j).choose_spec
  have hrow (i : Fin xs.length) : vsum (fun j => project₀ (rep i j))=project₀ (xs.get i) := by
    simp only [hrep,vsum,c,fn_cast]
    simpa only [List.get_eq_getElem,List.getElem_map,Fin.val_cast] using W.rows (Fin.cast hn i)
  have hcol (j : Fin ys.length) : vsum (fun i => project₀ (rep i j))=project₀ (ys.get j) := by
    simp only [hrep,vsum,c,fn_cast]
    rw [fn_cast hn (fun k => W.cell k (Fin.cast hm j))]
    simpa only [List.get_eq_getElem,List.getElem_map,Fin.val_cast] using W.cols (Fin.cast hm j)
  have eq : vsum xs.get = vsum ys.get := by simpa only [vsum,fn_get] using hx.2.trans hy.2.symm
  obtain ⟨u,hu,hr,hc⟩ := prescribed_matrix xs.get ys.get eq rep hrow hcol
  refine ⟨⟨u,hr,hc,?_,?_⟩⟩
  · rw [List.map_flatten,fn_map]
    simp only [fn_map,hu,hrep,c]
    rw [fn_flat_cast hn hm]
    exact W.accepted
  · rw [flat_total,fn_map]
    change total (List.ofFn (fun i => vsum (u i)))=t
    simp only [hr,fn_get,hx.2]

theorem raw_total (xs : List LevelZero) : DoubleTrace.wordTotal (xs.map Subtype.val) = (total xs).val := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (DoubleTrace.plus x.val) ih

private theorem raw_words_inj (xs ys : List LevelZero) (h : xs.map Subtype.val=ys.map Subtype.val) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨ha,ht⟩ := List.cons.inj h
      rw [Subtype.ext ha,ih ys ht]

theorem level_countable {P : List Germ → Prop} (count : CountableSet P) (t : LevelZero) :
    CountableSet (levelPull P t) := by
  obtain ⟨code,hinj⟩ := pull_countable P count t.val
  have good (xs : List LevelZero) (hx : levelPull P t xs) :
      PartitionLift.pull germ wordTotal Admissible P t.val (xs.map Subtype.val) :=
    ⟨by simpa only [List.map_map,Function.comp_def,project₀] using hx.1,
      (raw_total _).trans (congrArg Subtype.val hx.2), by
        intro x h; obtain ⟨a,_,rfl⟩ := List.mem_map.mp h; exact a.property⟩
  exact ⟨fun xs => code (xs.map Subtype.val), fun xs ys hx hy he =>
    raw_words_inj _ _ (hinj _ _ (good _ hx) (good _ hy) he)⟩

/-- Both defining conditions of N¹, as well as all three Δ conditions,
    hold for Pierce's explicit lower lift (2.10.3, printed p. 823). -/
structure FirstLevel (P : List LevelZero → Prop) : Prop where
  derived : DerivedConditions LevelZero P
  saturated : ∀ xs ys, P xs → ys.map project₀=xs.map project₀ → total ys=total xs → P ys
  strong_split : ∀ a tail, P (a::tail) → project₀ a ≠ 0 →
    ∃ b c, project₀ b ≠ 0 ∧ project₀ c ≠ 0 ∧ b+c=a ∧ P (b::c::tail)

theorem pull_first_level {P : List Germ → Prop} (D : DerivedConditions Germ P)
    (domain : ∀ qs, P qs → ∀ q ∈ qs, ∃ u : LevelZero, project₀ u=q)
    (t : LevelZero) (hone : P [project₀ t]) : FirstLevel (levelPull P t) where
  derived := {
    inhabited := ⟨[t],hone,MonoidLaws.add_zero _⟩
    nonemptyWords := fun _ h he => D.nonemptyWords _ h.1 (he ▸ rfl)
    countable := level_countable D.countable t
    collect := fun _ _ hx hn hc => pull_collected D t hx hn hc
    refine := pull_refines D domain
    split := fun _ _ hx ha => pull_split D hx ha }
  saturated := fun _ _ hx hg hs => pull_saturated hx hg hs
  strong_split := fun _ _ hx ha => pull_strong_split D domain hx ha

/-- Comparing a partition with the distinguished singleton through the
    refinement matrix shows that its sum is the common trace. -/
theorem total_of_singleton {A : Type} [Add A] [Zero A] [MonoidLaws A]
    {P : List A → Prop} (D : DerivedConditions A P) {t : A} (h : P [t])
    {xs : List A} (hx : P xs) : total xs=t := by
  obtain ⟨W⟩ := D.refine xs [t] hx h
  let only : Fin ([t].length) := ⟨0, Nat.zero_lt_succ 0⟩
  have cells (i : Fin xs.length) : W.cell i only=xs.get i := by
    have e : total (List.ofFn (n := 1) (W.cell i))=xs.get i := W.rows i
    change W.cell i 0 = xs.get i; simpa only [List.ofFn_succ,List.ofFn_zero,total,MonoidLaws.add_zero] using e
  have he := W.cols only; change total _ = t at he; simpa only [cells,fn_get] using he

theorem germ_total_eq (qs : List Germ) : germTotal qs=total qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact congrArg (q+·) ih

theorem subtype_word (xs : List DoubleTrace) (h : ∀ x ∈ xs, x.Admissible) :
    ∃ ys : List LevelZero, ys.map Subtype.val=xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,hy⟩ := ih (fun y hh => h y (by simp [hh]))
    exact ⟨⟨x,h _ (by simp)⟩::ys,by simp only [List.map_cons,hy]⟩

theorem image_level_pull {P : List Germ → Prop} (D : DerivedConditions Germ P)
    (domain : ∀ qs, P qs → ∀ q ∈ qs, ∃ u : LevelZero, project₀ u=q)
    (t : LevelZero) (hone : P [project₀ t]) :
    PartitionLift.image project₀ (levelPull P t)=P := by
  funext qs; apply propext
  constructor
  · rintro ⟨ys,hy,rfl⟩; exact hy.1
  · intro hq
    obtain ⟨xs,hg,ht,ha⟩ := realize_germ_word t qs (D.nonemptyWords _ hq)
      ((germ_total_eq qs).trans (total_of_singleton D hone hq)) (domain qs hq)
    obtain ⟨ys,rfl⟩ := subtype_word xs ha
    have hy : ys.map project₀=qs := by simpa only [List.map_map,Function.comp_def,project₀] using hg
    exact ⟨ys,⟨hy.symm ▸ hq,Subtype.ext ((raw_total ys).symm.trans ht)⟩,hy⟩

/-- Pierce, Chapter 21, Proposition 2.10.3. The existential witness is an
    actual N¹ partition family on N⁰. The projected family lives on the
    image of admissible traces in the larger type of germs. -/
theorem proposition_2_10_3 {P : List Germ → Prop} (D : DerivedConditions Germ P)
    (domain : ∀ qs, P qs → ∀ q ∈ qs, ∃ u : LevelZero, project₀ u=q)
    (t : LevelZero) (hone : P [project₀ t]) :
    ∃ B : List LevelZero → Prop, FirstLevel B ∧ PartitionLift.image project₀ B=P ∧ B [t] ∧
      ∀ C, FirstLevel C → PartitionLift.image project₀ C=P → C [t] → C=B := by
  refine ⟨levelPull P t,pull_first_level D domain t hone,image_level_pull D domain t hone,
    ⟨hone,MonoidLaws.add_zero _⟩,?_⟩
  intro C hC hproj hsingle
  funext xs; apply propext
  constructor
  · intro hc
    exact ⟨hproj ▸ (show PartitionLift.image project₀ C (xs.map project₀) from ⟨xs,hc,rfl⟩),
      total_of_singleton hC.derived hsingle hc⟩
  · rintro ⟨hx,ht⟩
    rw [← hproj] at hx
    obtain ⟨ys,hy,hg⟩ := hx
    exact hC.saturated _ _ hy hg.symm (ht.trans (total_of_singleton hC.derived hsingle hy).symm)

end FaithfulBorel.RigidKetonen.PiercePartitions

namespace FaithfulBorel.RigidKetonen.PiercePartitions

open DoubleTrace DecompositionProfiles

/-- Two additive maps into a common base. Compatible pairs record the
    projection and the trace of a partition in Pierce's lifting squares. -/
structure PairDiagram (A B C : Type) [Add A] [Zero A] [Add B] [Zero B] [Add C] [Zero C] where
  fstMap : A → C
  sndMap : B → C
  fst_zero : fstMap 0=0
  snd_zero : sndMap 0=0
  fst_add : ∀ a b, fstMap (a+b)=fstMap a+fstMap b
  snd_add : ∀ a b, sndMap (a+b)=sndMap a+sndMap b

namespace PairDiagram
variable {A B C : Type} [Add A] [Zero A] [Add B] [Zero B] [Add C] [Zero C]
  (D : PairDiagram A B C)

structure Pair where
  left : A
  right : B
  compatible : D.fstMap left=D.sndMap right

theorem Pair.ext {D : PairDiagram A B C} {x y : D.Pair}
    (h : x.left=y.left) (k : x.right=y.right) : x=y := by
  cases x; cases y; cases h; cases k; rfl

instance : Zero D.Pair := ⟨⟨0,0,D.fst_zero.trans D.snd_zero.symm⟩⟩
instance : Add D.Pair where
  add a b := ⟨a.left+b.left,a.right+b.right,by rw [D.fst_add,D.snd_add,a.compatible,b.compatible]⟩

instance [MonoidLaws A] [MonoidLaws B] : MonoidLaws D.Pair where
  add_assoc _ _ _ := Pair.ext (MonoidLaws.add_assoc _ _ _) (MonoidLaws.add_assoc _ _ _)
  add_comm _ _ := Pair.ext (MonoidLaws.add_comm _ _) (MonoidLaws.add_comm _ _)
  zero_add _ := Pair.ext (MonoidLaws.zero_add _) (MonoidLaws.zero_add _)
  add_zero _ := Pair.ext (MonoidLaws.add_zero _) (MonoidLaws.add_zero _)
  conical a b h := by
    obtain ⟨ha,hb⟩ := MonoidLaws.conical _ _ (congrArg Pair.left h)
    obtain ⟨hc,hd⟩ := MonoidLaws.conical _ _ (congrArg Pair.right h)
    exact ⟨Pair.ext ha hc,Pair.ext hb hd⟩

end PairDiagram

structure LabelSystem (U : CountableMonoid) (W : Type) [Add W] [Zero W] [MonoidLaws W] where
  model : ProfileModel U.Carrier W
  totalLabel : W → Germ
  totalLabel_zero : totalLabel 0=0
  totalLabel_add : ∀ a b, totalLabel (a+b)=totalLabel a+totalLabel b
  model_zero : model.label 0=0

namespace LabelSystem
variable {U : CountableMonoid} {W : Type} [Add W] [Zero W] [MonoidLaws W]
  (K : LabelSystem U W)

def lowerDiagram : PairDiagram W LevelZero Germ :=
  ⟨K.totalLabel,project₀,K.totalLabel_zero,rfl,K.totalLabel_add,fun _ _ => rfl⟩

abbrev Lower := K.lowerDiagram.Pair

noncomputable def upperDiagram : PairDiagram K.model.Image K.Lower W :=
  ⟨K.model.trace,PairDiagram.Pair.left,
    (K.model.trace_profile 0).trans K.model_zero,rfl,K.model.trace_add,fun _ _ => rfl⟩

abbrev Upper := K.upperDiagram.Pair

def trace (x : K.Upper) : DoubleTrace := x.right.right.val

theorem lower_square : TraceSquare (fun z : K.Lower => z.left) (fun z => z.right.val)
    germ K.totalLabel Admissible where
  commute z := z.compatible
  trace_admissible z := z.right.property
  lift p t ht hc := ⟨⟨p,⟨t,ht⟩,hc⟩,rfl,rfl,fun _ hp he => PairDiagram.Pair.ext hp (Subtype.ext he)⟩

theorem upper_square : TraceSquare (fun z : K.Upper => z.left) (fun z => z.right)
    (fun z => z.left) K.model.trace (fun _ => True) where
  commute z := z.compatible
  trace_admissible _ := trivial
  lift p t _ hc := ⟨⟨p,t,hc⟩,rfl,rfl,fun _ hp he => PairDiagram.Pair.ext hp he⟩

noncomputable def tower : TraceTower K.Upper K.model.Image (fun z => z.left) K.trace where
  Lower := K.Lower
  LowerProjected := W
  lowerZero := 0
  project₁ := fun z => z.left
  trace₁ := fun z => z.right.val
  trace₂ := fun z => z.right
  projectedTrace₁ := K.totalLabel
  projectedTrace₂ := K.model.trace
  lowerSquare := K.lower_square
  upperSquare := K.upper_square
  trace_comp _ := rfl
  projectedTrace₁_zero := K.totalLabel_zero
  projectedTrace₂_zero := (K.model.trace_profile 0).trans K.model_zero

private def fullTrace : LevelZero := ⟨full,Or.inr (Or.inl ⟨rfl,0,fun _ _ => rfl⟩)⟩

private noncomputable def normalize {M : Type} [Zero M] (x : M) : LevelZero := by
  classical
  exact if x=0 then 0 else fullTrace

private theorem normalize_add {M : Type} [Zero M] [Add M] [MonoidLaws M] (x y : M) :
    normalize (x+y)=normalize x+normalize y := by
  classical
  by_cases hx : x=0
  · subst x; simp only [MonoidLaws.zero_add,normalize,if_pos rfl]
    exact (MonoidLaws.zero_add _).symm
  by_cases hy : y=0
  · subst y; simp only [MonoidLaws.add_zero,normalize,if_pos rfl]
    exact (MonoidLaws.add_zero _).symm
  have he : x+y≠0 := fun h => hx ((MonoidLaws.conical _ _ h).1)
  simp only [normalize,if_neg hx,if_neg hy,if_neg he]
  apply Subtype.ext
  change full = plus full full
  exact (plus_full full).symm

variable {S : CountableMonoid} (i : PureEmbedding S.Carrier U.Carrier)
  (init : ∀ x : S.Carrier, x ≠ 0 → K.totalLabel (K.model.label (i.toFun x)) = germ full)

/-- Normalize exactly the image of the initial positive monoid. -/
noncomputable def lift (x : S.Carrier) : K.Upper :=
  ⟨K.model.profile (i.toFun x),⟨K.model.label (i.toFun x),normalize x,by
    classical
    by_cases hx : x=0
    · subst x; change K.totalLabel (K.model.label (i.toFun 0))=project₀ (normalize (0 : S.Carrier))
      rw [i.map_zero,K.model_zero,K.totalLabel_zero]; simp [normalize,project₀]; rfl
    · change K.totalLabel (K.model.label (i.toFun x))=project₀ (normalize x); exact (init x hx).trans (by simp [normalize,hx,project₀]; rfl)⟩,
    K.model.trace_profile _⟩

theorem lift_zero : K.lift i init 0=0 := by
  apply PairDiagram.Pair.ext
  · exact congrArg K.model.profile i.map_zero
  · apply PairDiagram.Pair.ext
    · exact (congrArg K.model.label i.map_zero).trans K.model_zero
    · change normalize (0 : S.Carrier)=0; simp [normalize]

theorem lift_add (a b : S.Carrier) : K.lift i init (a+b)=K.lift i init a+K.lift i init b := by
  apply PairDiagram.Pair.ext
  · exact (K.model.embedSubmonoid i).map_add _ _
  · exact PairDiagram.Pair.ext ((congrArg K.model.label (i.map_add _ _)).trans (K.model.add _ _))
      (normalize_add _ _)

/-- The Stone input is exposed separately on the specified, concrete upper
    labels. There are no external maps, squares, or arbitrary label monoids. -/
noncomputable def ranked (blocks : RankedBlocks K.Upper K.trace) : RankedRepresentation S.Carrier where
  labels := {
    Label := K.Upper, Projected := K.model.Image
    projected_zero_add := MonoidLaws.zero_add, projected_add_zero := MonoidLaws.add_zero
    embedding := K.model.embedSubmonoid i
    lift := K.lift i init, lift_zero := K.lift_zero i init, lift_add := K.lift_add i init
    project := fun z => z.left, project_add := fun _ _ => rfl, project_lift := fun _ => rfl
    trace := K.trace, trace_add := fun _ _ => rfl
    trace_lift := fun x hx => by change (normalize x).val=full; simp [normalize,hx,fullTrace]
    tower := K.tower }
  blocks := blocks

end LabelSystem
end FaithfulBorel.RigidKetonen.PiercePartitions

namespace FaithfulBorel.RigidKetonen.ModelStages

open PiercePartitions DecompositionProfiles

variable {S : CountableMonoid} (A : ModelStages S) {F : A.ExpansionFacts}
  (Q : (A.toConstruction F).Chain) (H : A.ValueLaws)

noncomputable instance realizedZero : Zero (A.RealizedValue Q H) := ⟨(A.limitProfile Q H).label 0⟩

theorem realized_surjective (w : A.RealizedValue Q H) :
    ∃ x, (A.limitProfile Q H).label x=w := by
  obtain ⟨w,x,h⟩ := w
  exact ⟨x,Subtype.ext h⟩

instance realizedLaws : MonoidLaws (A.RealizedValue Q H) where
  add_assoc u v w := by
    obtain ⟨a,rfl⟩ := A.realized_surjective Q H u
    obtain ⟨b,rfl⟩ := A.realized_surjective Q H v
    obtain ⟨c,rfl⟩ := A.realized_surjective Q H w
    simp only [← (A.limitProfile Q H).add,MonoidLaws.add_assoc]
  add_comm u v := by
    obtain ⟨a,rfl⟩ := A.realized_surjective Q H u
    obtain ⟨b,rfl⟩ := A.realized_surjective Q H v
    rw [← (A.limitProfile Q H).add, MonoidLaws.add_comm a b, (A.limitProfile Q H).add]
  zero_add w := by
    obtain ⟨a,rfl⟩ := A.realized_surjective Q H w
    change (A.limitProfile Q H).label 0 + _=_
    rw [← (A.limitProfile Q H).add,MonoidLaws.zero_add]
  add_zero w := by
    obtain ⟨a,rfl⟩ := A.realized_surjective Q H w
    change _ + (A.limitProfile Q H).label 0=_
    rw [← (A.limitProfile Q H).add,MonoidLaws.add_zero]
  conical u v he := by
    obtain ⟨a,rfl⟩ := A.realized_surjective Q H u
    obtain ⟨b,rfl⟩ := A.realized_surjective Q H v
    have hzero : SpecialSplit.IsSpecial (0 : (A.chainLimit Q).space.Carrier) := by
      intro x h; simpa only [MonoidLaws.zero_add] using h
    have e := (A.limitProfile Q H).separates 0 (a+b) hzero
      (((A.limitProfile Q H).add a b).trans he).symm
    obtain ⟨rfl,rfl⟩ := MonoidLaws.conical _ _ e.symm
    exact ⟨rfl,rfl⟩

/-- Explicit labels for the exact limit model of the scheduled chain. -/
noncomputable def pierceLabels : LabelSystem (A.chainLimit Q).space (A.RealizedValue Q H) :=
  ⟨A.limitProfile Q H,fun w => w.val.germ,A.limit_germ_zero Q H,fun _ _ => rfl,rfl⟩

/-- The only further input at this stage is the Boolean block realization
    on the specified label monoid. -/
noncomputable def rankedFromProfiles
    (blocks : RankedBlocks (A.pierceLabels Q H).Upper (A.pierceLabels Q H).trace) :
    RankedRepresentation S.Carrier :=
  (A.pierceLabels Q H).ranked (A.chainBase Q) (A.limit_germ_positive Q H) blocks

end FaithfulBorel.RigidKetonen.ModelStages

namespace FaithfulBorel.RigidKetonen.PiercePartitions

open DoubleTrace DecompositionProfiles

namespace LabelSystem
variable {U : CountableMonoid} {W : Type} [Add W] [Zero W] [MonoidLaws W] (K : LabelSystem U W)
variable (dom : ∀ w, ∃ x : LevelZero, project₀ x=K.totalLabel w)

private theorem vsum_left {n} (v : Fin n → K.Lower) :
    (vsum v).left = vsum (fun j => (v j).left) :=
  vsum_map (fun x : K.Lower => x.left) rfl (fun _ _ => rfl) _

private theorem vsum_right {n} (v : Fin n → K.Lower) :
    (vsum v).right = vsum (fun j => (v j).right) :=
  vsum_map (fun x : K.Lower => x.right) rfl (fun _ _ => rfl) _

include dom in
/-- Pierce 2.11.2, pp. 824–825. Lift prescribed level-one entries by
    refining their N⁰ traces against the two sets of exact trace margins. -/
theorem upper_prescribed_matrix {n m : Nat} (r : Fin n → K.Lower) (c : Fin m → K.Lower)
    (same : vsum r=vsum c) (g : Fin n → Fin m → W)
    (h₁ : ∀ i, vsum (g i)=(r i).left) (h₂ : ∀ j, vsum (fun i => g i j)=(c j).left) :
    ∃ u : Fin n → Fin m → K.Lower, (∀ i j,(u i j).left=g i j) ∧
      (∀ i,vsum (u i)=r i) ∧ ∀ j,vsum (fun i => u i j)=c j := by
  classical
  let z i j := (dom (g i j)).choose
  have hz (i j) : project₀ (z i j)=K.totalLabel (g i j) := (dom (g i j)).choose_spec
  have hrows i : vsum (fun j => project₀ (z i j))=project₀ (r i).right := by
    simp only [hz,← vsum_map K.totalLabel K.totalLabel_zero K.totalLabel_add,h₁]
    exact (r i).compatible
  have hcols j : vsum (fun i => project₀ (z i j))=project₀ (c j).right := by
    simp only [hz,← vsum_map K.totalLabel K.totalLabel_zero K.totalLabel_add,h₂]
    exact (c j).compatible
  have eq := (K.vsum_right r).symm.trans ((congrArg PairDiagram.Pair.right same).trans (K.vsum_right c))
  obtain ⟨f,hf,hr,hc⟩ := prescribed_matrix (fun i => (r i).right) (fun j => (c j).right) eq z hrows hcols
  let u i j : K.Lower := ⟨g i j,f i j,((hf i j).trans (hz i j)).symm⟩
  exact ⟨u,fun _ _ => rfl, fun i => PairDiagram.Pair.ext ((K.vsum_left _).trans (h₁ i))
    ((K.vsum_right _).trans (hr i)), fun j => PairDiagram.Pair.ext ((K.vsum_left _).trans (h₂ j))
    ((K.vsum_right _).trans (hc j))⟩

theorem total_left (xs : List K.Lower) : (total xs).left=total (xs.map PairDiagram.Pair.left) :=
  map_sum (fun x : K.Lower => x.left) rfl (fun _ _ => rfl) _

theorem total_right (xs : List K.Lower) : (total xs).right=total (xs.map PairDiagram.Pair.right) :=
  map_sum (fun x : K.Lower => x.right) rfl (fun _ _ => rfl) _

/-- Given two coordinate lists satisfying coordinatewise compatibility,
    assemble them into honest N¹ labels. -/
theorem zip_compatible (ws : List W) (xs : List LevelZero)
    (h : ws.map K.totalLabel=xs.map project₀) :
    ∃ us : List K.Lower, us.map PairDiagram.Pair.left=ws ∧ us.map PairDiagram.Pair.right=xs := by
  induction ws generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons x xs => cases h
  | cons w ws ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      obtain ⟨ha,ht⟩ := List.cons.inj h
      obtain ⟨us,hl,hr⟩ := ih xs ht
      exact ⟨(⟨w,x,ha⟩ : K.Lower)::us,by simp [hl],by simp [hr]⟩

include dom in
theorem realize_word (t : K.Lower) (ws : List W) (hn : ws ≠ []) (he : total ws=t.left) :
    ∃ us : List K.Lower, us.map PairDiagram.Pair.left=ws ∧ total us=t := by
  have gsum : germTotal (ws.map K.totalLabel)=project₀ t.right := by
    rw [germ_total_eq,← map_sum K.totalLabel K.totalLabel_zero K.totalLabel_add,he]
    exact t.compatible
  obtain ⟨xs,hx,ht,ha⟩ := realize_germ_word t.right (ws.map K.totalLabel)
    (fun h => hn (List.map_eq_nil_iff.mp h)) gsum (fun q h => by
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp h; exact dom w)
  obtain ⟨zs,rfl⟩ := subtype_word xs ha
  have hm : ws.map K.totalLabel=zs.map project₀ := by
    simpa only [List.map_map,Function.comp_def,project₀] using hx.symm
  obtain ⟨us,hu,hv⟩ := K.zip_compatible ws zs hm
  refine ⟨us,hu,PairDiagram.Pair.ext ?_ ?_⟩
  · rw [K.total_left,hu,he]
  · rw [K.total_right,hv]; exact Subtype.ext ((raw_total zs).symm.trans ht)

theorem lower_fiber_countable (w : W) : CountableSet (fun z : K.Lower => z.left=w) := by
  refine ⟨fun z => fiberCode z.right.val,?_⟩
  intro x y hx hy hc
  have he := hx.trans hy.symm
  exact PairDiagram.Pair.ext he (Subtype.ext (fiberCode_injective
    (x.compatible.symm.trans ((congrArg K.totalLabel he).trans y.compatible)) hc))

end LabelSystem
end FaithfulBorel.RigidKetonen.PiercePartitions

namespace FaithfulBorel.RigidKetonen.PiercePartitions

open DoubleTrace DecompositionProfiles

/-- Splitting a component by an accepted word of its own partition family
    must lift inside the given outer partition, preserving all other cells. -/
def Hierarchy {A B : Type} [Add A] [Zero A] (trace : A → B)
    (parts : A → List B → Prop) (P : List A → Prop) : Prop :=
  ∀ a tail labels, P (a::tail) → parts a labels →
    ∃ pieces, P (pieces++tail) ∧ total pieces=a ∧ pieces.map trace=labels

namespace LabelSystem
variable {U : CountableMonoid} {W : Type} [Add W] [Zero W] [MonoidLaws W] (K : LabelSystem U W)
variable (dom : ∀ w, ∃ x : LevelZero, project₀ x=K.totalLabel w)

def upperPull (P : List W → Prop) (t : K.Lower) (xs : List K.Lower) : Prop :=
  P (xs.map PairDiagram.Pair.left) ∧ total xs=t

def lowerWords (P : W → List Germ → Prop) (a : K.Lower) := levelPull (P a.left) a.right

/- The proof of 2.11.5 uses the immediately preceding rectangular-matrix
   lemma. The row-major ordering is preserved under componentwise projection. -/
include dom in
private theorem upper_refines {P : List W → Prop} (D : DerivedConditions W P)
    {t : K.Lower} (xs ys : List K.Lower) (hx : K.upperPull P t xs) (hy : K.upperPull P t ys) :
    Nonempty (MatrixWitness (K.upperPull P t) xs ys) := by
  let π := fun x : K.Lower => x.left
  obtain ⟨G⟩ := D.refine (xs.map π) (ys.map π) hx.1 hy.1
  let hn : xs.length=(xs.map π).length := (List.length_map _).symm
  let hm : ys.length=(ys.map π).length := (List.length_map _).symm
  let g (i : Fin xs.length) (j : Fin ys.length) := G.cell (Fin.cast hn i) (Fin.cast hm j)
  have hr i : vsum (g i)=π (xs.get i) := by
    simp only [vsum,g,fn_cast]
    simpa only [List.get_eq_getElem,List.getElem_map,Fin.val_cast] using G.rows (Fin.cast hn i)
  have hc j : vsum (fun i => g i j)=π (ys.get j) := by
    change total (List.ofFn (fun i : Fin xs.length => G.cell (Fin.cast hn i) (Fin.cast hm j)))=_
    rw [fn_cast hn (fun i => G.cell i (Fin.cast hm j))]
    simpa only [List.get_eq_getElem,List.getElem_map,Fin.val_cast] using G.cols (Fin.cast hm j)
  have eq : vsum xs.get=vsum ys.get := by simpa only [vsum,fn_get] using hx.2.trans hy.2.symm
  obtain ⟨u,hu,hur,huc⟩ := K.upper_prescribed_matrix dom xs.get ys.get eq g hr hc
  refine ⟨⟨u,hur,huc,?_,?_⟩⟩
  · rw [List.map_flatten,fn_map]
    simp only [fn_map,hu,g]
    rw [fn_flat_cast hn hm]; exact G.accepted
  · rw [flat_total,fn_map]
    change total (List.ofFn (fun i => vsum (u i)))=t
    simp only [hur,fn_get,hx.2]

private theorem coarsens_insert_zero {A : Type} [Add A] [Zero A] [MonoidLaws A] (xs : List A) :
    Coarsens xs (0::xs) := by
  let bins := [] :: xs.map (fun x => [x])
  refine ⟨bins,?_,?_⟩
  · have hh : (xs.map (fun x => [x])).flatten=xs := by
      induction xs with | nil => rfl | cons _ _ ih => simp [ih]
    simp [bins,hh]
  · change 0::(xs.map (fun x => [x])).map total=0::xs
    simp [List.map_map, Function.comp_def,total,MonoidLaws.add_zero]

include dom in
private theorem upper_strong_split {P : List W → Prop} (D : DerivedConditions W P)
    {t a : K.Lower} {tail} (h : K.upperPull P t (a::tail)) (ha : a.left ≠ 0) :
    ∃ b c : K.Lower, b.left≠0 ∧ c.left≠0 ∧ b+c=a ∧ K.upperPull P t (b::c::tail) := by
  obtain ⟨x,y,hx,hy,hadd,hmem⟩ := D.split a.left (tail.map PairDiagram.Pair.left) h.1 ha
  have hsum : total [x,y]=a.left := by simp only [total,MonoidLaws.add_zero,hadd]
  obtain ⟨us,hus,hut⟩ := K.realize_word dom a [x,y] (by simp) hsum
  cases us with
  | nil => cases hus
  | cons b rest =>
    cases rest with
    | nil => cases hus
    | cons c more =>
      obtain ⟨hb,ht⟩ := List.cons.inj hus
      obtain ⟨hc,hm⟩ := List.cons.inj ht
      obtain rfl := List.map_eq_nil_iff.mp hm
      have bc : b+c=a := by simpa only [total,MonoidLaws.add_zero] using hut
      refine ⟨b,c,hb.symm ▸ hx,hc.symm ▸ hy,bc,?_,?_⟩
      · simpa only [List.map_cons,hb,hc] using hmem
      · exact (MonoidLaws.add_assoc b c (total tail)).symm.trans ((congrArg (·+total tail) bc).trans h.2)

private def zeroGermCell : K.Lower :=
  ⟨0,zeroFunction,K.totalLabel_zero.trans (germ_of_finite (t := zeroFunction.val) ⟨0,fun _ _ => rfl⟩).symm⟩

include dom in
private theorem upper_split {P : List W → Prop} (D : DerivedConditions W P)
    {t a : K.Lower} {tail} (h : K.upperPull P t (a::tail)) (ha : a≠0) :
    ∃ b c : K.Lower, b≠0 ∧ c≠0 ∧ b+c=a ∧ K.upperPull P t (b::c::tail) := by
  by_cases hl : a.left=0
  · have hr : a.right≠0 := fun e => ha (PairDiagram.Pair.ext hl e)
    have nonzero : K.zeroGermCell≠0 := fun e => zeroFunction_ne (congrArg PairDiagram.Pair.right e)
    have add : K.zeroGermCell+a=a := PairDiagram.Pair.ext (MonoidLaws.zero_add _) (zeroFunction_add hr)
    refine ⟨K.zeroGermCell,a,nonzero,ha,add,?_,?_⟩
    · exact D.collect _ _ h.1 (by simp) (coarsens_insert_zero _)
    · exact (MonoidLaws.add_assoc _ _ (total tail)).symm.trans ((congrArg (·+total tail) add).trans h.2)
  · obtain ⟨b,c,hb,hc,bc,hq⟩ := K.upper_strong_split dom D h hl
    exact ⟨b,c,fun e => hb (congrArg PairDiagram.Pair.left e),
      fun e => hc (congrArg PairDiagram.Pair.left e),bc,hq⟩

theorem upper_hierarchy {P : List W → Prop} {words : W → List Germ → Prop}
    (hier : Hierarchy K.totalLabel words P) (t : K.Lower) :
    Hierarchy (fun x : K.Lower => x.right) (K.lowerWords words) (K.upperPull P t) := by
  intro a tail xs houter hinner
  obtain ⟨ws,hmem,hsum,hg⟩ := hier a.left (tail.map PairDiagram.Pair.left) (xs.map project₀) houter.1 hinner.1
  obtain ⟨us,hleft,hright⟩ := K.zip_compatible ws xs hg
  have hu : total us=a := PairDiagram.Pair.ext ((K.total_left us).trans ((congrArg total hleft).trans hsum))
    ((K.total_right us).trans ((congrArg total hright).trans hinner.2))
  exact ⟨us,⟨by simpa only [List.map_append,hleft] using hmem,
    (sum_append us tail).trans ((congrArg (·+total tail) hu).trans houter.2)⟩,hu,hright⟩

structure SecondLevel (words : W → List Germ → Prop) (P : List K.Lower → Prop) : Prop where
  derived : DerivedConditions K.Lower P
  hierarchy : Hierarchy (fun x : K.Lower => x.right) (K.lowerWords words) P
  saturated : ∀ xs ys, P xs → ys.map PairDiagram.Pair.left=xs.map PairDiagram.Pair.left →
    total ys=total xs → P ys
  strong_split : ∀ (a : K.Lower) tail, P (a::tail) → a.left ≠ 0 →
    ∃ b c : K.Lower, b.left≠0 ∧ c.left≠0 ∧ b+c=a ∧ P (b::c::tail)

include dom in
theorem pull_second_level {P : List W → Prop} {words : W → List Germ → Prop}
    (D : DerivedConditions W P) (hier : Hierarchy K.totalLabel words P)
    (t : K.Lower) (hone : P [t.left]) : K.SecondLevel words (K.upperPull P t) where
  derived := {
    inhabited := ⟨[t],hone,MonoidLaws.add_zero _⟩
    nonemptyWords := fun _ h he => D.nonemptyWords _ h.1 (he ▸ rfl)
    countable := by
      obtain ⟨code,inj⟩ := preimage_words_countable (fun z : K.Lower => z.left) P D.countable K.lower_fiber_countable
      exact ⟨code,fun _ _ hx hy he => inj _ _ hx.1 hy.1 he⟩
    collect := fun _ _ hx hn co => ⟨D.collect _ _ hx.1 (fun he => hn (List.map_eq_nil_iff.mp he))
      (co.map (fun z : K.Lower => z.left) rfl (fun _ _ => rfl)),co.sum.symm.trans hx.2⟩
    refine := K.upper_refines dom D
    split := fun _ _ h ha => K.upper_split dom D h ha }
  hierarchy := K.upper_hierarchy hier t
  saturated := fun _ _ h hg hs => ⟨hg.symm ▸ h.1,hs.trans h.2⟩
  strong_split := fun _ _ h ha => K.upper_strong_split dom D h ha

include dom in
/-- Pierce 2.11.5, printed pp. 825–826. The upper family is a genuine
    countable family of finite partitions satisfying the strict hierarchy,
    both splitting requirements, and congruence saturation. -/
theorem proposition_2_11_5 {P : List W → Prop} {words : W → List Germ → Prop}
    (D : DerivedConditions W P) (hier : Hierarchy K.totalLabel words P) (t : K.Lower) (hone : P [t.left]) :
    ∃ B : List K.Lower → Prop, K.SecondLevel words B ∧ PartitionLift.image PairDiagram.Pair.left B=P ∧ B [t] ∧
      ∀ C, K.SecondLevel words C → PartitionLift.image PairDiagram.Pair.left C=P → C [t] → C=B := by
  refine ⟨K.upperPull P t,K.pull_second_level dom D hier t hone,?_,⟨hone,MonoidLaws.add_zero _⟩,?_⟩
  · funext ws; apply propext
    constructor
    · rintro ⟨xs,hxs,rfl⟩; exact hxs.1
    · intro h
      obtain ⟨xs,hmap,ht⟩ := K.realize_word dom t ws (D.nonemptyWords _ h) (total_of_singleton D hone h)
      exact ⟨xs,⟨hmap.symm ▸ h,ht⟩,hmap⟩
  · intro C hc hp hsingle
    funext xs; apply propext
    constructor
    · intro hx
      exact ⟨hp ▸ (show PartitionLift.image PairDiagram.Pair.left C (xs.map PairDiagram.Pair.left)
        from ⟨xs,hx,rfl⟩),total_of_singleton hc.derived hsingle hx⟩
    · rintro ⟨hq,ht⟩
      rw [← hp] at hq
      obtain ⟨ys,hy,hmap⟩ := hq
      exact hc.saturated _ _ hy hmap.symm (ht.trans (total_of_singleton hc.derived hsingle hy).symm)

end LabelSystem
end FaithfulBorel.RigidKetonen.PiercePartitions

namespace FaithfulBorel.RigidKetonen.PiercePartitions

open DoubleTrace DecompositionProfiles

variable {A B : Type} [Add A] [Zero A] [MonoidLaws A] [Add B] [Zero B] [MonoidLaws B]

def MatrixLifting (π : A → B) (good : B → Prop) : Prop :=
  ∀ {n m} (r : Fin n → A) (c : Fin m → A), vsum r=vsum c →
    ∀ g : Fin n → Fin m → B, (∀ i j, good (g i j)) →
    (∀ i,vsum (g i)=π (r i)) → (∀ j,vsum (fun i => g i j)=π (c j)) →
    ∃ u : Fin n → Fin m → A, (∀ i j,π (u i j)=g i j) ∧
      (∀ i,vsum (u i)=r i) ∧ ∀ j,vsum (fun i => u i j)=c j

private def two (a b : A) : Fin 2 → A :=
  Fin.cases a (fun _ => b)

private theorem sum_two (a b : A) : vsum (two a b)=a+b := by
  simp only [vsum,List.ofFn_succ,List.ofFn_zero,two,Fin.cases_zero,Fin.cases_succ,total,MonoidLaws.add_zero]


private theorem fin_two {P : Fin 2 → Prop} (ha : P 0) (hb : P 1) : ∀ i, P i :=
  Fin.cases ha (Fin.cases hb (fun i => i.elim0))

private theorem sum_two_any (f : Fin 2 → A) : vsum f=f 0 + f 1 := by
  have he : f=two (f 0) (f 1) := funext (fin_two rfl rfl)
  exact (congrArg (fun x => vsum x) he).trans (sum_two _ _)

local instance : Std.Associative (α := A) (·+·) := ⟨MonoidLaws.add_assoc⟩
local instance : Std.Commutative (α := A) (·+·) := ⟨MonoidLaws.add_comm⟩

private theorem total_pair (cols : List (A×A)) : total (cols.map (fun p => p.1+p.2))=
    total (cols.map Prod.fst)+total (cols.map Prod.snd) := by
  induction cols with
  | nil => exact (MonoidLaws.zero_add _).symm
  | cons x xs ih => simp only [List.map_cons,total,ih]; ac_rfl

def constrained (π : A → B) (P : List B → Prop) (a : A) (xs : List A) : Prop :=
  P (xs.map π) ∧ total xs=a

private theorem distribute_partition {π : A → B} {good : B → Prop} (lift : MatrixLifting π good)
    (a b : A) (zs : List A) (cols : List (B×B)) (h : total zs=a+b)
    (he : cols.map (fun p => p.1+p.2)=zs.map π)
    (g₁ : ∀ w ∈ cols.map Prod.fst, good w) (g₂ : ∀ w ∈ cols.map Prod.snd, good w)
    (ha : total (cols.map Prod.fst)=π a) (hb : total (cols.map Prod.snd)=π b) :
    ∃ rows : List (A×A), (rows.map Prod.fst).map π=cols.map Prod.fst ∧
      (rows.map Prod.snd).map π=cols.map Prod.snd ∧ total (rows.map Prod.fst)=a ∧
        total (rows.map Prod.snd)=b ∧ rows.map (fun p => p.1+p.2)=zs := by
  have hl : cols.length=zs.length := by simpa using congrArg List.length he
  let r := two a b
  let c (j : Fin cols.length) := zs.get (Fin.cast hl j)
  let g (i : Fin 2) (j : Fin cols.length) := two (cols.get j).1 (cols.get j).2 i
  have c_as_list : List.ofFn c=zs := (fn_cast hl _).trans (fn_get _)
  have eq : vsum r=vsum c := by rw [show vsum r=a+b from sum_two _ _,← h]; exact congrArg total c_as_list.symm
  have gfirst : List.ofFn (g 0)=cols.map Prod.fst :=
    (fn_map Prod.fst cols.get).symm.trans (congrArg (List.map Prod.fst) (fn_get cols))
  have gsecond : List.ofFn (g 1)=cols.map Prod.snd :=
    (fn_map Prod.snd cols.get).symm.trans (congrArg (List.map Prod.snd) (fn_get cols))
  have goodCells : ∀ i j, good (g i j) := by
    refine fin_two (fun j => g₁ _ (gfirst ▸ fn_mem _ j)) (fun j => g₂ _ (gsecond ▸ fn_mem _ j))
  have grow : ∀ i,vsum (g i)=π (r i) := fin_two ((congrArg total gfirst).trans ha) ((congrArg total gsecond).trans hb)
  have gcol (j : Fin cols.length) : vsum (fun i => g i j)=π (c j) := by
    have hget := congrArg (fun l : List B => l[j.val]?) he
    have hpos : j.val<zs.length := hl ▸ j.isLt
    have h' : (cols.get j).1+(cols.get j).2=π (c j) := by
      simp only [List.getElem?_map, List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem hpos] at hget
      exact Option.some.inj hget
    exact (sum_two (cols.get j).1 (cols.get j).2).trans h'
  obtain ⟨u,hu,ur,uc⟩ := lift r c eq g goodCells grow gcol
  let pairs j := (u 0 j,u 1 j)
  refine ⟨List.ofFn pairs,?_,?_,?_,?_,?_⟩
  · simpa only [fn_map,pairs,hu] using gfirst
  · simpa only [fn_map,pairs,hu] using gsecond
  · simpa only [fn_map,pairs,vsum] using (show vsum (u 0)=a from ur 0)
  · simpa only [fn_map,pairs,vsum] using (show vsum (u 1)=b from ur 1)
  · rw [fn_map]
    have hs j := (sum_two_any (fun i => u i j)).symm.trans (uc j)
    simpa only [pairs,hs] using c_as_list

theorem constrained_add (π : A → B) (πadd : ∀ x y, π (x+y)=π x+π y) (good : B → Prop)
    (lift : MatrixLifting π good) (a b : A) (P Q : List B → Prop)
    (gp : ∀ xs, P xs → ∀ w ∈ xs, good w) (gq : ∀ xs, Q xs → ∀ w ∈ xs, good w)
    (sp : ∀ xs, P xs → total xs=π a) (sq : ∀ xs, Q xs → total xs=π b) :
    constrained π (profilePlus P Q) (a+b)=profilePlus (constrained π P a) (constrained π Q b) := by
  funext zs; apply propext
  constructor
  · rintro ⟨⟨cols,hp,hq,he⟩,ht⟩
    obtain ⟨rows,hl,hr,h₁,h₂,hs⟩ := distribute_partition lift a b zs cols ht he
      (gp _ hp) (gq _ hq) (sp _ hp) (sq _ hq)
    exact ⟨rows,⟨hl.symm ▸ hp,h₁⟩,⟨hr.symm ▸ hq,h₂⟩,hs⟩
  · rintro ⟨cols,⟨hp,ha⟩,⟨hq,hb⟩,rfl⟩
    refine ⟨⟨cols.map (fun p => (π p.1,π p.2)),?_,?_,?_⟩,?_⟩
    · simpa only [List.map_map,Function.comp_def] using hp
    · simpa only [List.map_map,Function.comp_def] using hq
    · simp only [List.map_map,Function.comp_def,πadd]
    · rw [total_pair,ha,hb]

private theorem lower_lifting : MatrixLifting project₀ (fun q => ∃ u : LevelZero, project₀ u=q) := by
  intro n m r c eq g good hr hc
  let rep i j := (good i j).choose
  have hrep i j : project₀ (rep i j)=g i j := (good i j).choose_spec
  obtain ⟨u,hu,h₁,h₂⟩ := prescribed_matrix r c eq rep (by simpa only [hrep] using hr)
    (by simpa only [hrep] using hc)
  exact ⟨u,fun i j => (hu i j).trans (hrep i j),h₁,h₂⟩

/-- Addition of lower compatible pairs agrees with the actual partition
    monoid operation, computed by taking same-length coordinatewise sums. -/
theorem lower_pull_add (a b : LevelZero) (P Q : List Germ → Prop)
    (Dp : DerivedConditions Germ P) (Dq : DerivedConditions Germ Q)
    (gp : ∀ xs, P xs → ∀ w ∈ xs, ∃ u : LevelZero, project₀ u=w)
    (gq : ∀ xs, Q xs → ∀ w ∈ xs, ∃ u : LevelZero, project₀ u=w)
    (hp : P [project₀ a]) (hq : Q [project₀ b]) :
    levelPull (profilePlus P Q) (a+b)=profilePlus (levelPull P a) (levelPull Q b) :=
  constrained_add project₀ (fun _ _ => rfl) _ lower_lifting _ _ _ _ gp gq
    (fun _ h => total_of_singleton Dp hp h) (fun _ h => total_of_singleton Dq hq h)

namespace LabelSystem
variable {U : CountableMonoid} {W : Type} [Add W] [Zero W] [MonoidLaws W] (K : LabelSystem U W)

/-- The corresponding statement one level higher, using Pierce 2.11.2. -/
theorem upper_pull_add (dom : ∀ w, ∃ t : LevelZero, project₀ t=K.totalLabel w)
    (a b : K.Lower) (P Q : List W → Prop) (Dp : DerivedConditions W P) (Dq : DerivedConditions W Q)
    (hp : P [a.left]) (hq : Q [b.left]) :
    K.upperPull (profilePlus P Q) (a+b)=profilePlus (K.upperPull P a) (K.upperPull Q b) := by
  have lifts : MatrixLifting (fun z : K.Lower => z.left) (fun _ => True) := by
    intro n m r c e g _ hr hc; exact K.upper_prescribed_matrix dom r c e g hr hc
  exact constrained_add _ (fun _ _ => rfl) _ lifts _ _ _ _ (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ h => total_of_singleton Dp hp h) (fun _ h => total_of_singleton Dq hq h)

end LabelSystem
end FaithfulBorel.RigidKetonen.PiercePartitions

namespace FaithfulBorel.RigidKetonen.PierceMatrix

open MatrixRefinement (Matrix Balanced rowsCols weighted)
open SpecialSplit (copies copies_add IsSpecial)

abbrev Grid := Matrix Nat
def empty : Grid := ⟨0,0,0,0⟩
def merge (p q : Grid) : Grid := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def stripes (p : Grid) := rowsCols p.a p.b p.c p.d
def size (p : Grid) := p.a + p.b + p.c + p.d

theorem grid_ext {p q : Grid} (a : p.a=q.a) (b : p.b=q.b) (c : p.c=q.c) (d : p.d=q.d) :
    p=q := by cases p; cases q; congr

@[simp] theorem merge_empty (x : Grid) : merge x empty = x := by cases x; simp [merge,empty]
@[simp] theorem empty_merge (x : Grid) : merge empty x = x := by cases x; simp [merge,empty]
@[simp] theorem stripes_empty : stripes empty = empty := rfl
theorem merge_assoc (x y z : Grid) : merge (merge x y) z = merge x (merge y z) := by
  simp [merge, Nat.add_assoc]
theorem merge_comm (x y : Grid) : merge x y = merge y x := by simp [merge, Nat.add_comm]
theorem stripes_merge (x y : Grid) : stripes (merge x y) = merge (stripes x) (stripes y) := by
  apply grid_ext <;> dsimp [stripes,rowsCols,merge] <;> omega
theorem merge_stripes_balanced (r s : Grid) : Balanced (merge r (stripes s)) ↔ Balanced r := by
  dsimp [Balanced, merge, stripes, rowsCols]
  omega

variable {M : Type} [Add M] [Zero M] [MonoidLaws M]

/-- Positive row and column margins of the equation to be refined. -/
structure Margins (M : Type) [Add M] [Zero M] where
  values : Matrix M
  equation : values.a + values.b = values.c + values.d
  positive : values.a ≠ 0 ∧ values.b ≠ 0 ∧ values.c ≠ 0 ∧ values.d ≠ 0

local instance {A : Type} [Add A] [Zero A] [MonoidLaws A] :
    Std.Associative (α := A) (· + ·) := ⟨MonoidLaws.add_assoc⟩
local instance {A : Type} [Add A] [Zero A] [MonoidLaws A] :
    Std.Commutative (α := A) (· + ·) := ⟨MonoidLaws.add_comm⟩

theorem weighted_empty (g : Matrix M) : weighted g empty = 0 := by
  simp [weighted, empty, copies, MonoidLaws.zero_add]
theorem weighted_merge (g : Matrix M) (p q : Grid) :
    weighted g (merge p q) = weighted g p + weighted g q := by
  simp only [weighted, merge, copies_add]
  ac_rfl
theorem copies_pair (x y : M) (k : Nat) : copies (x+y) k = copies x k + copies y k := by
  induction k with
  | zero => exact (MonoidLaws.add_zero 0).symm
  | succ k ih => simp only [copies, ih]; ac_rfl

variable (D : Margins M)

private theorem shift (a b c d k : Nat) :
    weighted D.values ⟨a+k,b+k,c,d⟩ = weighted D.values ⟨a,b,c+k,d+k⟩ := by
  calc
    _ = weighted D.values ⟨a,b,c,d⟩ + copies (D.values.a+D.values.b) k := by
      simp only [weighted, copies_add, copies_pair]; ac_rfl
    _ = weighted D.values ⟨a,b,c,d⟩ + copies (D.values.c+D.values.d) k := by rw [D.equation]
    _ = _ := by simp only [weighted,copies_add,copies_pair]; ac_rfl

/-- All decompositions of a balanced grid give the same old value:
changing the two row multiplicities together trades equal column
multiplicities using the original margin equation. No cancellation in M. -/
theorem weight_unique {p q : Grid} (h : stripes p = stripes q) :
    weighted D.values p = weighted D.values q := by
  have one : ∀ p q : Grid, stripes p = stripes q → q.a ≤ p.a →
      weighted D.values p = weighted D.values q := by
    rintro ⟨a,b,c,d⟩ ⟨e,f,g,k⟩ h le
    change e ≤ a at le
    simp only [stripes,rowsCols,Matrix.mk.injEq] at h
    let t := a-e
    have diff : e+t=a := by dsimp [t]; omega
    have b' : f+t=b := by omega
    have c' : c+t=g := by omega
    have d' : d+t=k := by omega
    simpa only [diff,b',c',d'] using shift D e f c d t
  by_cases hle : q.a ≤ p.a
  · exact one _ _ h hle
  · exact (one _ _ h.symm (by omega)).symm

private theorem coeff_zero (x : M) (hx : x ≠ 0) (n : Nat) (h : copies x n = 0) : n=0 := by
  cases n with
  | zero => rfl
  | succ n => exact False.elim (hx (MonoidLaws.conical _ _ h).2)

theorem weight_zero {p : Grid} (h : weighted D.values p = 0) : p = empty := by
  obtain ⟨abc,d⟩ := MonoidLaws.conical _ _ h
  obtain ⟨ab,c⟩ := MonoidLaws.conical _ _ abc
  obtain ⟨a,b⟩ := MonoidLaws.conical _ _ ab
  obtain ⟨pa,pb,pc,pd⟩ := D.positive
  exact grid_ext (coeff_zero _ pa _ a) (coeff_zero _ pb _ b)
    (coeff_zero _ pc _ c) (coeff_zero _ pd _ d)

abbrev Raw (M : Type) := M × Grid
def combine (x y : Raw M) : Raw M := (x.1+y.1, merge x.2 y.2)
def nilRaw : Raw M := (0,empty)

/-- Add or remove any collection of whole stripes, transferring the
corresponding margins to the old component. The equivalence closure is
Pierce's quotient in Chapter 21, Proposition 2.14.2, pp. 829–831. -/
inductive Path (D : Margins M) : Raw M → Raw M → Prop where
  | move (x : M) (r p : Grid) :
    Path D (x,merge r (stripes p)) (x+weighted D.values p,r)
  | refl (x) : Path D x x
  | symm {x y} : Path D x y → Path D y x
  | trans {x y z} : Path D x y → Path D y z → Path D x z

def setoid : Setoid (Raw M) := ⟨Path D, ⟨.refl, .symm, .trans⟩⟩
def Extension := Quotient (setoid D)
def present (x : Raw M) : Extension D := Quotient.mk (setoid D) x

theorem Path.translate {x y : Raw M} (h : Path D x y) (z : Raw M) :
    Path D (combine z x) (combine z y) := by
  induction h with
  | move x r p =>
    simpa only [combine, merge_assoc, MonoidLaws.add_assoc] using
      Path.move (D:=D) (z.1+x) (merge z.2 r) p
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem combine_comm (x y : Raw M) : combine x y = combine y x := by
  dsimp [combine]; rw [MonoidLaws.add_comm x.1 y.1,merge_comm]

instance : Zero (Extension D) := ⟨present D nilRaw⟩
instance : Add (Extension D) := ⟨fun x y => Quotient.liftOn₂ x y (fun a b => present D (combine a b))
  (by intro a b c d ac bd; apply Quotient.sound
      exact (show Path D (combine a b) (combine c b) by
        rw [combine_comm a b, combine_comm c b]
        exact Path.translate D ac b).trans (Path.translate D bd c))⟩

theorem present_add (x y : Raw M) : present D x + present D y = present D (combine x y) := rfl
omit [MonoidLaws M] in
theorem present_eq {x y : Raw M} : present D x = present D y ↔ Path D x y := ⟨fun h => Quotient.exact (s:=setoid D) h, fun h => Quotient.sound (s:=setoid D) h⟩

omit [MonoidLaws M] in
/-- An elementary move preserves every property invariant under a stripe
transfer, in either direction. -/
theorem invariant (P : Raw M → Prop) (step : ∀ x r p,
    P (x, merge r (stripes p)) ↔ P (x+weighted D.values p,r)) {x y} (h : Path D x y) :
    P x ↔ P y := by
  induction h with
  | move => exact step _ _ _
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

/-- A bare cell, or the zero presentation, admits no nontrivial elementary
move. Each stripe has size two and every old margin is nonzero. -/
theorem isolated {x : Raw M} (h0 : x.1 = 0) (hs : size x.2 ≤ 1) {y} (h : Path D x y) : y=x := by
  apply (invariant D (fun z => z=x) ?_ h).mp rfl
  intro g r p
  constructor
  · intro eq
    have sz := congrArg (fun z : Raw M => size z.2) eq
    have small : size (merge r (stripes p)) ≤ 1 := Nat.le_trans (Nat.le_of_eq sz) hs
    dsimp [size,merge,stripes,rowsCols] at small
    have pe : p = empty := by apply grid_ext <;> dsimp [nilRaw,empty] <;> omega
    simpa only [pe, stripes_empty, merge_empty, weighted_empty, MonoidLaws.add_zero] using eq
  · intro eq
    have old : g + weighted D.values p = 0 := (congrArg Prod.fst eq).trans h0
    have pe := weight_zero D (MonoidLaws.conical _ _ old).2
    simpa only [pe, stripes_empty, merge_empty, weighted_empty, MonoidLaws.add_zero] using eq

theorem present_zero {x : Raw M} (h : present D x = 0) : x=nilRaw := by
  exact isolated D (x:=nilRaw) rfl (by change 0 ≤ 1; decide) (((present_eq D).mp h).symm)

instance : MonoidLaws (Extension D) where
  add_assoc x y z := by
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    induction z using Quotient.inductionOn with | _ c =>
    apply congrArg (present D)
    simp [combine, MonoidLaws.add_assoc,merge_assoc]
  add_comm x y := by
    induction x,y using Quotient.inductionOn₂ with | _ a b =>
    exact congrArg (present D) (combine_comm a b)
  add_zero x := by
    induction x using Quotient.inductionOn with | _ a =>
    apply congrArg (present D); simp [combine,nilRaw, MonoidLaws.add_zero]
  zero_add x := by
    induction x using Quotient.inductionOn with | _ a =>
    apply congrArg (present D); simp [combine,nilRaw, MonoidLaws.zero_add]
  conical x y := by
    induction x,y using Quotient.inductionOn₂ with | _ a b =>
    intro h
    have eq := present_zero D (x:=combine a b) h
    obtain ⟨am,bm⟩ := MonoidLaws.conical _ _ (congrArg Prod.fst eq)
    have grid := congrArg Prod.snd eq
    change merge a.2 b.2 = empty at grid
    simp only [merge,empty,Matrix.mk.injEq] at grid
    constructor
    · apply congrArg (present D); apply Prod.ext am; apply grid_ext <;> dsimp [nilRaw,empty] <;> omega
    · apply congrArg (present D); apply Prod.ext bm; apply grid_ext <;> dsimp [nilRaw,empty] <;> omega

/-- The value of a presentation in the balanced fiber, which contains all
presentations of old elements. -/
def Value (s : M) (v : Raw M) : Prop :=
  ∃ c : Grid, stripes c = v.2 ∧ v.1 + weighted D.values c = s

theorem value_move (s g : M) (r p : Grid) :
    Value D s (g,merge r (stripes p)) ↔ Value D s (g+weighted D.values p,r) := by
  constructor
  · rintro ⟨c, hc, hs⟩
    change stripes c = merge r (stripes p) at hc
    have balanced : Balanced (merge r (stripes p)) := by
      rw [← hc]
      exact MatrixRefinement.balanced_rowsCols _ _ _ _
    obtain ⟨i,j,k,l,_,hr⟩ :=
      MatrixRefinement.balanced_decomposition r ((merge_stripes_balanced r p).mp balanced)
    let b : Grid := ⟨i,j,k,l⟩
    have hb : stripes b = r := hr.symm
    have same : stripes (merge b p) = stripes c := (stripes_merge b p).trans (by rw [hb,hc])
    have vals := weight_unique D same
    rw [weighted_merge] at vals
    refine ⟨b,hb,?_⟩
    calc
      _ = g + (weighted D.values b + weighted D.values p) := by change (g+_)+_= _; ac_rfl
      _ = s := (congrArg (g+·) vals).trans hs
  · rintro ⟨c, hc, hs⟩
    refine ⟨merge c p, (stripes_merge c p).trans (by rw [hc]), ?_⟩
    change g + weighted D.values (merge c p) = s
    rw [weighted_merge]
    change (g+weighted D.values p)+weighted D.values c=s at hs
    exact (show g + (weighted D.values c + weighted D.values p) =
      (g+weighted D.values p)+weighted D.values c by ac_rfl).trans hs

def old (a : M) : Extension D := present D (a,empty)

theorem old_add (a b : M) : old D (a+b) = old D a + old D b := rfl
omit [MonoidLaws M] in
theorem old_zero : old D 0 = 0 := rfl

theorem old_injective {a b : M} (h : old D a = old D b) : a=b := by
  have ha : Value D a (a,empty) := ⟨empty,rfl, by simp [weighted_empty, MonoidLaws.add_zero]⟩
  obtain ⟨p,hp,hs⟩ := (invariant D (Value D a) (value_move D a) ((present_eq D).mp h)).mp ha
  have ev := weight_unique D (p:=p) (q:=empty) hp
  simpa only [ev,weighted_empty,MonoidLaws.add_zero] using hs.symm

/-- Purity follows without cancellation: the alternating sum of any
matrix representing an old element vanishes. Its old contribution then
comes from a sum of rows and columns. -/
def embedding : PureEmbedding M (Extension D) where
  toFun := old D
  injective := old_injective D
  map_add := old_add D
  map_zero := old_zero D
  pure := by
    intro a b z
    induction z using Quotient.inductionOn with | _ v =>
    intro h
    have hb : Value D b (b,empty) := ⟨empty,rfl, by simp [weighted_empty,MonoidLaws.add_zero]⟩
    obtain ⟨c,hc,_⟩ := (invariant D (Value D b) (value_move D b) ((present_eq D).mp h)).mpr hb
    change stripes c = merge empty v.2 at hc
    rw [empty_merge] at hc
    refine ⟨v.1+weighted D.values c, Quotient.sound (s:=setoid D) ?_⟩
    change Path D (v.1+weighted D.values c,empty) (v.1,v.2)
    have move := (Path.move (D:=D) v.1 empty c).symm
    simpa only [empty_merge, hc] using move

def bare (r : Grid) : Extension D := present D (0,r)

theorem bare_special {r : Grid} (hr : size r ≤ 1) : IsSpecial (bare D r) := by
  intro t
  induction t using Quotient.inductionOn with | _ x =>
  intro h
  have eq := isolated D (x:=(0,r)) rfl hr (((present_eq D).mp h).symm)
  have old0 : x.1 = 0 := by simpa only [combine,MonoidLaws.zero_add] using congrArg Prod.fst eq
  have grids := congrArg Prod.snd eq
  change merge r x.2 = r at grids
  have ea := congrArg Matrix.a grids
  have eb := congrArg Matrix.b grids
  have ec := congrArg Matrix.c grids
  have ed := congrArg Matrix.d grids
  apply congrArg (present D)
  apply Prod.ext old0
  apply grid_ext <;> dsimp [merge,nilRaw,empty] at * <;> omega

theorem bare_nonzero {r : Grid} (hne : r ≠ empty) : bare D r ≠ 0 :=
  fun h => hne (congrArg Prod.snd (present_zero D h))

def unit00 : Grid := ⟨1,0,0,0⟩
def unit01 : Grid := ⟨0,1,0,0⟩
def unit10 : Grid := ⟨0,0,1,0⟩
def unit11 : Grid := ⟨0,0,0,1⟩
def cells : Matrix (Extension D) := ⟨bare D unit00,bare D unit01,bare D unit10,bare D unit11⟩

theorem cells_special : IsSpecial (cells D).a ∧ IsSpecial (cells D).b ∧
    IsSpecial (cells D).c ∧ IsSpecial (cells D).d :=
  ⟨bare_special D (r:=unit00) (by decide),bare_special D (r:=unit01) (by decide),
    bare_special D (r:=unit10) (by decide),bare_special D (r:=unit11) (by decide)⟩

theorem cells_nonzero : (cells D).a ≠ 0 ∧ (cells D).b ≠ 0 ∧ (cells D).c ≠ 0 ∧ (cells D).d ≠ 0 :=
  ⟨bare_nonzero D (fun h => Nat.noConfusion (congrArg Matrix.a h : 1=0)),
    bare_nonzero D (fun h => Nat.noConfusion (congrArg Matrix.b h : 1=0)),
    bare_nonzero D (fun h => Nat.noConfusion (congrArg Matrix.c h : 1=0)),
    bare_nonzero D (fun h => Nat.noConfusion (congrArg Matrix.d h : 1=0))⟩

theorem bare_merge (p q : Grid) : bare D p + bare D q = bare D (merge p q) := by
  apply congrArg (present D)
  simp [combine,MonoidLaws.zero_add]

def scale (p : Grid) (n : Nat) : Grid := ⟨p.a*n,p.b*n,p.c*n,p.d*n⟩
theorem copies_bare (v : Grid) (n : Nat) : copies (bare D v) n = bare D (scale v n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copies, ih, bare_merge]
    apply congrArg (bare D)
    simp [scale,merge,Nat.mul_succ]

theorem cells_weight (r : Grid) : weighted (cells D) r = bare D r := by
  simp only [weighted, cells, copies_bare, bare_merge]
  apply congrArg (bare D)
  cases r
  simp [scale, merge, unit00, unit01, unit10, unit11]

theorem transfer (p : Grid) : old D (weighted D.values p) = bare D (stripes p) := by
  apply Quotient.sound (s:=setoid D)
  change Path D (weighted D.values p,empty) (0,stripes p)
  simpa only [MonoidLaws.zero_add,empty_merge] using (Path.move (D:=D) 0 empty p).symm

/-- The four equations realizing the original two rows and two columns. -/
theorem margins :
    old D D.values.a = (cells D).a + (cells D).b ∧
    old D D.values.b = (cells D).c + (cells D).d ∧
    old D D.values.c = (cells D).a + (cells D).c ∧
    old D D.values.d = (cells D).b + (cells D).d := by
  simp only [cells,bare_merge]
  refine ⟨?_,?_,?_,?_⟩
  all_goals first
    | simpa [unit00,unit01,unit10,unit11,stripes,merge,rowsCols,weighted,copies,MonoidLaws.zero_add,MonoidLaws.add_zero]
        using transfer D unit00
    | simpa [unit00,unit01,unit10,unit11,stripes,merge,rowsCols,weighted,copies,MonoidLaws.zero_add,MonoidLaws.add_zero]
        using transfer D unit01
    | simpa [unit00,unit01,unit10,unit11,stripes,merge,rowsCols,weighted,copies,MonoidLaws.zero_add,MonoidLaws.add_zero]
        using transfer D unit10
    | simpa [unit00,unit01,unit10,unit11,stripes,merge,rowsCols,weighted,copies,MonoidLaws.zero_add,MonoidLaws.add_zero]
        using transfer D unit11

theorem generated (x : Extension D) :
    ∃ a r, x = old D a + weighted (cells D) r := by
  induction x using Quotient.inductionOn with | _ p =>
  refine ⟨p.1,p.2,?_⟩
  rw [cells_weight]
  apply congrArg (present D)
  simp [combine,empty_merge,MonoidLaws.add_zero]

/-- Proposition 2.14.2(c). An equality between old elements separates
the coefficients into entire stripes and gives equality already in M. -/
theorem recover_margins (g g' : M) (r : Grid)
    (h : old D g + weighted (cells D) r = old D g') :
    ∃ p : Grid, r = stripes p ∧ g' = g + weighted D.values p := by
  have init : Value D g' (g',empty) := ⟨empty,rfl, by simp [weighted_empty,MonoidLaws.add_zero]⟩
  rw [cells_weight] at h
  have path := (present_eq D).mp h
  obtain ⟨p,hp,he⟩ := (invariant D (Value D g') (value_move D g') path).mpr init
  refine ⟨p, ?_, ?_⟩
  · simpa only [combine,empty_merge] using hp.symm
  · simpa only [combine,MonoidLaws.add_zero] using he.symm

/-- Supply the algebraic refinement data used by the rigid extension proof. -/
def presentationData : MatrixRefinement.Data M (Extension D) where
  includeOld := old D
  injective := old_injective D
  map_zero := old_zero D
  map_add := old_add D
  cells := cells D
  row₀ := D.values.a
  row₁ := D.values.b
  col₀ := D.values.c
  col₁ := D.values.d
  first_row := (margins D).1
  second_row := (margins D).2.1
  first_col := (margins D).2.2.1
  second_col := (margins D).2.2.2
  generated := generated D
  balanced_between_old x y r h := by
    obtain ⟨p,rfl,_⟩ := recover_margins D x y r h
    exact MatrixRefinement.balanced_rowsCols _ _ _ _

theorem special_generated (h : SpecialGenerated M) : SpecialGenerated (Extension D) := by
  intro x
  obtain ⟨a,r,rfl⟩ := generated D x
  obtain ⟨s,t,u,v⟩ := cells_special D
  exact ((h a).map (embedding D)).add
    (((((SpecialSum.ofSpecial s).copies r.a).add ((SpecialSum.ofSpecial t).copies r.b)).add
      ((SpecialSum.ofSpecial u).copies r.c)).add ((SpecialSum.ofSpecial v).copies r.d))

private theorem countable_prod {A B : Type} (ha : CountableIndex A) (hb : CountableIndex B) :
    CountableIndex (A × B) := by
  classical
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  let pair := SpecialSplit.pairCode
  let read (k : Nat) : Nat × Nat :=
    if h : ∃ p : Nat × Nat, pair p.1 p.2=k then h.choose else (0,0)
  have recover (i j : Nat) : read (pair i j) = (i,j) := by
    have hp : ∃ p : Nat × Nat, pair p.1 p.2=pair i j := ⟨(i,j),rfl⟩
    simp only [read,dif_pos hp]
    obtain ⟨p,q⟩ := SpecialSplit.pairCode_injective hp.choose_spec
    exact Prod.ext p q
  refine ⟨fun k => (f (read k).1,g (read k).2), fun ⟨a,b⟩ => ?_⟩
  obtain ⟨i,hi⟩ := hf a
  obtain ⟨j,hj⟩ := hg b
  exact ⟨pair i j, by dsimp only; rw [recover]; exact Prod.ext hi hj⟩

omit [MonoidLaws M] in
theorem countable (hM : CountableIndex M) : CountableIndex (Extension D) := by
  have hn : CountableIndex Nat := ⟨id,fun n => ⟨n,rfl⟩⟩
  obtain ⟨f,hf⟩ := countable_prod hM (countable_prod (countable_prod hn hn) (countable_prod hn hn))
  let encode (x : M × (Nat × Nat) × (Nat × Nat)) : Extension D :=
    present D (x.1,⟨x.2.1.1,x.2.1.2,x.2.2.1,x.2.2.2⟩)
  refine ⟨fun n => encode (f n), ?_⟩
  intro z
  induction z using Quotient.inductionOn with | _ x =>
  obtain ⟨n,hn⟩ := hf (x.1,(x.2.a,x.2.b),(x.2.c,x.2.d))
  exact ⟨n, congrArg encode hn⟩

/-- An assignment of old elements and the four new cells in a target
m-monoid, with compatible margins as in Proposition 2.14.2(d). -/
structure Assignment {M : Type} [Add M] [Zero M] (D : Margins M) (N : Type) [Add N] [Zero N] where
  map : M → N
  map_zero : map 0 = 0
  reflect_zero : ∀ x, map x = 0 → x=0
  map_add : ∀ x y, map (x+y) = map x + map y
  cells : Matrix N
  nz : cells.a ≠ 0 ∧ cells.b ≠ 0 ∧ cells.c ≠ 0 ∧ cells.d ≠ 0
  row₀ : map D.values.a = cells.a + cells.b
  row₁ : map D.values.b = cells.c + cells.d
  col₀ : map D.values.c = cells.a + cells.c
  col₁ : map D.values.d = cells.b + cells.d

namespace Assignment
variable {D : Margins M} {N : Type} [Add N] [Zero N] [MonoidLaws N] (H : Assignment D N)

omit [MonoidLaws M] [MonoidLaws N] in
private theorem copy_map (x : M) (n : Nat) : H.map (copies x n) = copies (H.map x) n := by
  induction n with
  | zero => exact H.map_zero
  | succ n ih => simp only [copies, H.map_add, ih]

omit [MonoidLaws M] in
private theorem stripe_map (r : Grid) : weighted H.cells (stripes r) = H.map (weighted D.values r) := by
  simp only [weighted,stripes,rowsCols,H.map_add,H.copy_map,H.row₀,H.row₁,H.col₀,H.col₁,
    copies_add,copies_pair]
  ac_rfl

def evaluate (p : Raw M) := H.map p.1 + weighted H.cells p.2

omit [MonoidLaws M] in
private theorem respects {x y} (h : Path D x y) : H.evaluate x = H.evaluate y := by
  induction h with
  | move x r p =>
    simp only [evaluate, weighted_merge, H.stripe_map, H.map_add]
    ac_rfl
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h j => exact h.trans j

/-- The extension of a compatible morphism. -/
def lift : Extension D → N := Quotient.lift H.evaluate (fun _ _ h => H.respects h)

omit [MonoidLaws M] in
theorem lift_old (a : M) : H.lift (old D a) = H.map a := by
  change H.map a + weighted H.cells empty = H.map a
  rw [weighted_empty, MonoidLaws.add_zero]

omit [MonoidLaws M] in
theorem lift_bare (r : Grid) : H.lift (bare D r) = weighted H.cells r := by
  change H.map 0 + weighted H.cells r = weighted H.cells r
  rw [H.map_zero,MonoidLaws.zero_add]

omit [MonoidLaws M] in
theorem lift_cells : H.lift (PierceMatrix.cells D).a = H.cells.a ∧
    H.lift (PierceMatrix.cells D).b = H.cells.b ∧ H.lift (PierceMatrix.cells D).c = H.cells.c ∧
    H.lift (PierceMatrix.cells D).d = H.cells.d := by
  simp [PierceMatrix.cells, H.lift_bare, unit00,unit01,unit10,unit11,weighted,copies,
    MonoidLaws.zero_add,MonoidLaws.add_zero]

theorem lift_add (x y : Extension D) : H.lift (x+y) = H.lift x + H.lift y := by
  induction x,y using Quotient.inductionOn₂ with | _ a b =>
  change H.evaluate (combine a b) = H.evaluate a + H.evaluate b
  simp only [evaluate,combine,weighted_merge,H.map_add]
  ac_rfl

omit [MonoidLaws M] in
theorem lift_zero : H.lift 0 = 0 := (H.lift_old 0).trans H.map_zero

omit [MonoidLaws M] in
theorem lift_reflects_zero (x : Extension D) (h : H.lift x = 0) : x=0 := by
  induction x using Quotient.inductionOn with | _ v =>
  obtain ⟨a,b⟩ := MonoidLaws.conical _ _ h
  have v0 := H.reflect_zero _ a
  obtain ⟨abc,hd⟩ := MonoidLaws.conical _ _ b
  obtain ⟨ab,hc⟩ := MonoidLaws.conical _ _ abc
  obtain ⟨ha,hb⟩ := MonoidLaws.conical _ _ ab
  obtain ⟨na,nb,nc,nd⟩ := H.nz
  apply congrArg (present D)
  exact Prod.ext v0 (grid_ext (coeff_zero _ na _ ha) (coeff_zero _ nb _ hb)
    (coeff_zero _ nc _ hc) (coeff_zero _ nd _ hd))

end Assignment

/-- The algebraic matrix step of Lemma 2.20.1(b), including zero margins.
For four positive margins the construction above also gives four nonzero
special cells and the prescribed-morphism extension. -/
theorem refine_in_extension (S : CountableMonoid) (sp : SpecialGenerated S.Carrier)
    (a b c d : S.Carrier) (eq : a+b=c+d) :
    ∃ N : CountableMonoid, ∃ f : PureEmbedding S.Carrier N.Carrier,
      SpecialGenerated N.Carrier ∧ ∃ p q r s : N.Carrier,
        f.toFun a = p+q ∧ f.toFun b = r+s ∧ f.toFun c = p+r ∧ f.toFun d = q+s := by
  by_cases ha : a=0
  · subst a
    refine ⟨S,PureEmbedding.id _,sp,0,0,c,d,?_,?_,?_,?_⟩ <;>
      simp only [PureEmbedding.id,MonoidLaws.zero_add,MonoidLaws.add_zero] at eq ⊢ <;> first | exact eq | exact eq.symm
  by_cases hb : b=0
  · subst b
    refine ⟨S,PureEmbedding.id _,sp,c,d,0,0,?_,?_,?_,?_⟩ <;>
      simp only [PureEmbedding.id,MonoidLaws.zero_add,MonoidLaws.add_zero] at eq ⊢ <;> first | exact eq | exact eq.symm
  by_cases hc : c=0
  · subst c
    refine ⟨S,PureEmbedding.id _,sp,0,a,0,b,?_,?_,?_,?_⟩ <;>
      simp only [PureEmbedding.id,MonoidLaws.zero_add,MonoidLaws.add_zero] at eq ⊢ <;> first | exact eq | exact eq.symm
  by_cases hd : d=0
  · subst d
    refine ⟨S,PureEmbedding.id _,sp,a,0,b,0,?_,?_,?_,?_⟩ <;>
      simp only [PureEmbedding.id,MonoidLaws.zero_add,MonoidLaws.add_zero] at eq ⊢ <;> first | exact eq | exact eq.symm
  let margins' : Margins S.Carrier := ⟨⟨a,b,c,d⟩,eq,ha,hb,hc,hd⟩
  let N : CountableMonoid := {Carrier := Extension margins', countable := countable margins' S.countable}
  exact ⟨N,embedding margins',special_generated margins' sp,(cells margins').a,(cells margins').b,
    (cells margins').c,(cells margins').d,margins margins'⟩

end FaithfulBorel.RigidKetonen.PierceMatrix

namespace FaithfulBorel.RigidKetonen.PierceSubmodels

open DecompositionProfiles (total profilePlus)
open DoubleTrace (Germ)
open SpecialSplit (Morphism)

abbrev Word := List Germ
abbrev Value (M : Type) := M → Word → Prop

variable {M : Type} [Add M] [Zero M]

private local instance {A : Type} [Add A] [Zero A] [MonoidLaws A] :
    Std.Associative (α := A) (·+·) := ⟨MonoidLaws.add_assoc⟩
private local instance {A : Type} [Add A] [Zero A] [MonoidLaws A] :
    Std.Commutative (α := A) (·+·) := ⟨MonoidLaws.add_comm⟩

private theorem total_append {A : Type} [Add A] [Zero A] [MonoidLaws A]
    (xs ys : List A) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => exact (MonoidLaws.zero_add _).symm
  | cons a xs ih =>
    change a + total (xs ++ ys) = (a + total xs) + total ys
    rw [ih, MonoidLaws.add_assoc]

private theorem total_perm {xs ys : Word} (p : xs.Perm ys) : total xs = total ys := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact congrArg (a+·) ih
  | swap x y _ => dsimp [total]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

private theorem total_collect (parts : List Word) : total (parts.map total) = total parts.flatten := by
  induction parts with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatten_cons, total, total_append, ih]

private theorem total_cols (cols : List (Germ × Germ)) :
    total (cols.map (fun c => c.1 + c.2)) = total (cols.map Prod.fst) + total (cols.map Prod.snd) := by
  induction cols with
  | nil => exact (MonoidLaws.zero_add _).symm
  | cons c cs ih => simp only [List.map_cons, total, ih]; ac_rfl

/-- A finitary derivation of a word from the supplied seed assignments.
Collection allows arbitrary permutation and empty blocks. The final rule
is the duplication requirement added in the manuscript to Pierce 2.15.2. -/
inductive Generated (τ : M → Germ) (seed : Value M) : Value M
  | single (e : M) : Generated τ seed e [τ e]
  | given {e xs} : seed e xs → Generated τ seed e xs
  | sum {e f} (cols : List (Germ × Germ)) :
      Generated τ seed e (cols.map Prod.fst) → Generated τ seed f (cols.map Prod.snd) →
      Generated τ seed (e+f) (cols.map (fun c => c.1+c.2))
  | collect {e xs} (parts : List Word) : parts ≠ [] → parts.flatten.Perm xs →
      Generated τ seed e xs → Generated τ seed e (parts.map total)
  | duplicate {e xs} : Generated τ seed e (InitialSubmodel.w :: xs) →
      Generated τ seed e (InitialSubmodel.w :: InitialSubmodel.w :: xs)

/-- The closure axioms do not require that a sum of pieces can be lifted
back to an actual decomposition in the index monoid. -/
structure Closed (τ : M → Germ) (V : Value M) : Prop where
  single : ∀ e, V e [τ e]
  subadd : ∀ {e f xs}, profilePlus (V e) (V f) xs → V (e+f) xs
  collect : ∀ {e xs}, V e xs → ∀ parts : List Word, parts ≠ [] →
    parts.flatten.Perm xs → V e (parts.map total)
  duplicate : ∀ {e xs}, V e (InitialSubmodel.w :: xs) →
    V e (InitialSubmodel.w :: InitialSubmodel.w :: xs)

omit [Zero M] in
theorem generated_closed (τ : M → Germ) (seed : Value M) : Closed τ (Generated τ seed) where
  single := Generated.single
  subadd := fun ⟨cols, u, v, eq⟩ => eq ▸ Generated.sum cols u v
  collect := fun u parts ne p => .collect parts ne p u
  duplicate := Generated.duplicate

omit [Zero M] in
/-- Universal property of the least submodel closure of the seed words. -/
theorem least {τ : M → Germ} {seed V : Value M} (closed : Closed τ V)
    (contains : ∀ {e xs}, seed e xs → V e xs) {e xs} (d : Generated τ seed e xs) : V e xs := by
  induction d with
  | single e => exact closed.single e
  | given h => exact contains h
  | sum cols _ _ ih jh => exact closed.subadd ⟨cols,ih,jh,rfl⟩
  | collect parts ne p _ ih => exact closed.collect ih parts ne p
  | duplicate _ ih => exact closed.duplicate ih

omit [Zero M] in
theorem idempotent (τ : M → Germ) (seed : Value M) :
    Generated τ (Generated τ seed) = Generated τ seed := by
  funext e xs
  apply propext
  exact ⟨least (generated_closed τ seed) id, Generated.given⟩

/-- Each word in the closure has exactly the trace of its index. -/
theorem common_trace (τ : Morphism M Germ) {seed : Value M}
    (seedTrace : ∀ {e xs}, seed e xs → total xs = τ.map e) {e xs}
    (d : Generated τ.map seed e xs) : total xs = τ.map e := by
  induction d with
  | single e => exact MonoidLaws.add_zero _
  | given h => exact seedTrace h
  | sum cols _ _ ih jh => rw [total_cols, ih, jh, τ.add]
  | collect parts _ p _ ih => exact (total_collect parts).trans ((total_perm p).trans ih)
  | duplicate _ ih =>
    change InitialSubmodel.w + (InitialSubmodel.w + _) = _
    rw [← MonoidLaws.add_assoc, InitialSubmodel.w_add_w]
    exact ih

omit [Zero M] in
theorem nonempty_word {τ : M → Germ} {seed : Value M}
    (seedNE : ∀ {e xs}, seed e xs → xs ≠ []) {e xs}
    (d : Generated τ seed e xs) : xs ≠ [] := by
  induction d with
  | single _ => simp
  | given h => exact seedNE h
  | sum cols _ _ ih _ =>
    intro eq
    exact ih (by simp [List.map_eq_nil_iff.mp eq])
  | collect _ ne _ _ _ => simpa using ne
  | duplicate _ _ => simp

private theorem zero_parts (xs : Word) (h : total xs = 0) : ∀ a ∈ xs, a = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := MonoidLaws.conical _ _ h
    intro t ht
    exact (List.mem_cons.mp ht).elim (fun eq => eq.trans ha) (ih hs t)

private theorem zero_word (n : Nat) {τ : M → Germ} {seed : Value M} (h0 : τ 0 = 0) :
    Generated τ seed 0 (List.replicate (n+1) 0) := by
  let parts : List Word := [0] :: List.replicate n []
  have perm : parts.flatten.Perm [τ 0] := by simp [parts,h0]
  have h := Generated.collect (τ := τ) (seed := seed) parts (by simp [parts]) perm (Generated.single 0)
  simpa [parts, List.map_replicate, total, MonoidLaws.zero_add, List.replicate_succ] using h

/-- The zero algebra of tuple values consists precisely of all nonempty
words of zeros. The common-trace homomorphism reflects zero. -/
theorem zero_iff (τ : Morphism M Germ) {seed : Value M}
    (seedNE : ∀ {e xs}, seed e xs → xs ≠ []) (seedTrace : ∀ {e xs}, seed e xs → total xs = τ.map e)
    (xs : Word) : Generated τ.map seed 0 xs ↔ xs ≠ [] ∧ ∀ a ∈ xs, a = 0 := by
  constructor
  · intro d
    exact ⟨nonempty_word seedNE d, zero_parts xs ((common_trace τ seedTrace d).trans τ.zero)⟩
  · rintro ⟨ne, zeros⟩
    have allzero : xs = List.replicate xs.length 0 := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        have htl : ∀ t ∈ xs, t = 0 := fun t ht => zeros t (by simp [ht])
        cases xs with
        | nil => simp [zeros a (by simp)]
        | cons b bs =>
          rw [List.length_cons, List.replicate_succ]
          exact (congrArg (· :: b :: bs) (zeros a (by simp))).trans
            (congrArg (0 :: ·) (ih (by simp) htl))
    cases xs with
    | nil => contradiction
    | cons a xs =>
      rw [allzero]
      exact zero_word xs.length τ.zero

theorem reflects_zero (τ : Morphism M Germ) {seed : Value M}
    (seedTrace : ∀ {e xs}, seed e xs → total xs = τ.map e) {e}
    (h : Generated τ.map seed e = Generated τ.map seed 0) : e = 0 := by
  have d := Generated.single (τ := τ.map) (seed := seed) e
  rw [h] at d
  apply τ.reflectZero
  simpa only [total, MonoidLaws.add_zero] using (common_trace τ seedTrace d).trans τ.zero

/-- All trace coordinates initially used are covered by a single enumeration.
This includes the singleton traces even if no seed word is assigned at a given index. -/
structure CoordinateEnumeration (τ : M → Germ) (seed : Value M) where
  atom : Nat → Germ
  trace : ∀ e, ∃ n, atom n = τ e
  letter : ∀ {e xs}, seed e xs → ∀ t ∈ xs, ∃ n, atom n = t

private def natListCode : List Nat → Nat
  | [] => 0
  | n::ns => SpecialSplit.pairCode n (natListCode ns) + 1

private theorem natListCode_inj {xs ys : List Nat} (h : natListCode xs = natListCode ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [natListCode]
  | cons x xs ih =>
    cases ys with
    | nil => simp [natListCode] at h
    | cons y ys =>
      obtain ⟨rfl,h'⟩ := SpecialSplit.pairCode_injective (Nat.succ.inj h)
      exact congrArg (x :: ·) (ih h')

/-- Countable index and countably many seed words at each index yield a
global enumeration of their coordinates. Empty seed fibers are allowed. -/
noncomputable def enumerateCoordinates {τ : M → Germ} {seed : Value M} (count : CountableIndex M)
    (words : ∀ e, ∃ enum : Nat → Option Word, ∀ xs, seed e xs → ∃ n, enum n = some xs) :
    CoordinateEnumeration τ seed := by
  classical
  let index := count.choose
  let word (e : M) := (words e).choose
  let eval : Nat × Nat × Nat → Germ := fun (i,j,k) =>
    match word (index i) j with
    | some xs => xs[k]?.getD 0
    | none => 0
  let key : Nat × Nat × Nat → Nat := fun p => SpecialSplit.pairCode p.1 (SpecialSplit.pairCode p.2.1 p.2.2)
  have ki {p q : Nat × Nat × Nat} (h : key p = key q) : p = q := by
    obtain ⟨h₁,h₂⟩ := SpecialSplit.pairCode_injective h
    obtain ⟨h₂,h₃⟩ := SpecialSplit.pairCode_injective h₂
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  let decode (n : Nat) : Nat × Nat × Nat := if h : ∃ p, key p = n then h.choose else (0,0,0)
  have atKey (p) : decode (key p) = p := by
    have h : ∃ q, key q = key p := ⟨p,rfl⟩
    simpa only [decode,dif_pos h] using ki h.choose_spec
  let atom (n : Nat) := if n % 2 = 0 then τ (index (n/2)) else eval (decode (n/2))
  refine ⟨atom, ?_, ?_⟩
  · intro e
    obtain ⟨n, hn⟩ := count.choose_spec e
    exact ⟨n*2, by simpa [atom,index] using congrArg τ hn⟩
  · intro e xs hxs t ht
    obtain ⟨i,hi⟩ := count.choose_spec e
    obtain ⟨j,hj⟩ := (words e).choose_spec xs hxs
    obtain ⟨k,hk,hval⟩ := List.mem_iff_getElem.mp ht
    let p := (i,j,k)
    refine ⟨2*key p+1, ?_⟩
    have odd : (2*key p+1)%2 ≠ 0 := by omega
    have half : (2*key p+1)/2 = key p := by omega
    simp only [atom, if_neg odd, half, atKey]
    change (match word (index i) j with | some s => s[k]?.getD 0 | none => 0) = t
    have hij : word (index i) j = some xs := by change word (count.choose i) j = _; rw [hi]; exact hj
    simp only [hij, List.getElem?_eq_getElem hk, Option.getD_some, hval]

private def Expressed (atom : Nat → Germ) (t : Germ) : Prop :=
  ∃ ns : List Nat, total (ns.map atom) = t

private theorem express_add {atom : Nat → Germ} {x y} (h : Expressed atom x) (k : Expressed atom y) :
    Expressed atom (x+y) := by
  obtain ⟨xs,rfl⟩ := h
  obtain ⟨ys,rfl⟩ := k
  exact ⟨xs++ys, by rw [List.map_append,total_append]⟩

private theorem express_sum {atom : Nat → Germ} {xs : Word} (h : ∀ t ∈ xs, Expressed atom t) :
    Expressed atom (total xs) := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih => exact express_add (h x (by simp)) (ih (fun t ht => h t (by simp [ht])))

omit [Zero M] in
private theorem express_generated {τ : M → Germ} {seed : Value M}
    (C : CoordinateEnumeration τ seed) {e xs} (d : Generated τ seed e xs) :
    ∀ t ∈ xs, Expressed C.atom t := by
  have single {t} (h : ∃ n, C.atom n = t) : Expressed C.atom t := by
    obtain ⟨n,rfl⟩ := h
    exact ⟨[n],MonoidLaws.add_zero _⟩
  induction d with
  | single e =>
    intro t ht
    exact (List.mem_singleton.mp ht) ▸ single (C.trace e)
  | given h => exact fun t ht => single (C.letter h t ht)
  | sum cols _ _ ih jh =>
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact express_add (ih p.1 (List.mem_map.mpr ⟨p,hp,rfl⟩)) (jh p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩))
  | collect parts _ p _ ih =>
    intro t ht
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp ht
    exact express_sum (fun a ha => ih a (p.mem_iff.mp (List.mem_flatten.mpr ⟨ys,hy,ha⟩)))
  | duplicate _ ih => intro t ht; apply ih; simpa using ht

omit [Zero M] in
/-- The closure has countably many words at each element. The code of a
coordinate records a finite sum of atoms; the code of a word records the
list of its coordinate codes. -/
theorem generated_countable {τ : M → Germ} {seed : Value M} (C : CoordinateEnumeration τ seed)
    (e : M) : CountableIndex {xs // Generated τ seed e xs} := by
  classical
  let coord (x : Germ) := if h : Expressed C.atom x then natListCode h.choose else 0
  have ci {x y : Germ} (hx : Expressed C.atom x) (hy : Expressed C.atom y) (eq : coord x = coord y) : x = y := by
    have hn : hx.choose = hy.choose := natListCode_inj (by simpa [coord,hx,hy] using eq)
    exact hx.choose_spec.symm.trans ((congrArg (fun ns : List Nat => total (ns.map C.atom)) hn).trans hy.choose_spec)
  have wi {xs ys : Word} (hx : ∀ t ∈ xs, Expressed C.atom t) (hy : ∀ t ∈ ys, Expressed C.atom t)
      (eq : xs.map coord = ys.map coord) : xs = ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons x xs ih =>
      cases ys with
      | nil => cases eq
      | cons y ys =>
        obtain ⟨he,ht⟩ := List.cons.inj eq
        have hhead := ci (hx x (by simp)) (hy y (by simp)) he
        have htail := ih (fun t h => hx t (by simp [h])) (fun t h => hy t (by simp [h])) ht
        rw [hhead,htail]
  let code (xs : Word) := natListCode (xs.map coord)
  let decode (n : Nat) : {xs // Generated τ seed e xs} :=
    if h : ∃ xs, Generated τ seed e xs ∧ code xs = n then ⟨h.choose,h.choose_spec.1⟩
    else ⟨[τ e],Generated.single _⟩
  refine ⟨decode, fun xs => ⟨code xs.val, ?_⟩⟩
  have h : ∃ ys, Generated τ seed e ys ∧ code ys = code xs.val := ⟨xs.val,xs.property,rfl⟩
  apply Subtype.ext
  simpa only [decode,dif_pos h] using wi (express_generated C h.choose_spec.1)
    (express_generated C xs.property) (natListCode_inj h.choose_spec.2)

omit [Zero M] in
/-- Pierce 2.15.3. A common trace is automatically additive under
subadditivity of word values. The proof adds the two singleton words. -/
theorem trace_add_of_closed {τ : M → Germ} {V : Value M} (C : Closed τ V)
    (trace : ∀ {e xs}, V e xs → total xs = τ e) (a b : M) : τ (a+b) = τ a + τ b := by
  have h : V (a+b) [τ a + τ b] := C.subadd
    ⟨[(τ a,τ b)], C.single a, C.single b, rfl⟩
  exact (trace h).symm.trans (MonoidLaws.add_zero _)

/-- A measure-monoid submodel with nonempty countable word values. -/
structure Submodel (M : Type) [Add M] [Zero M] where
  trace : Morphism M Germ
  value : Value M
  closed : Closed trace.map value
  common : ∀ {e xs}, value e xs → total xs = trace.map e
  nonempty_words : ∀ {e xs}, value e xs → xs ≠ []
  countable : ∀ e, CountableIndex {xs // value e xs}

/-- Create the submodel generated by a compatible seed assignment. -/
noncomputable def fromSeeds (τ : Morphism M Germ) (seed : Value M)
    (count : CountableIndex M)
    (enum : ∀ e, ∃ f : Nat → Option Word, ∀ xs, seed e xs → ∃ n, f n = some xs)
    (common : ∀ {e xs}, seed e xs → total xs = τ.map e)
    (nonempty_words : ∀ {e xs}, seed e xs → xs ≠ []) : Submodel M where
  trace := τ
  value := Generated τ.map seed
  closed := generated_closed _ _
  common := common_trace τ common
  nonempty_words := nonempty_word nonempty_words
  countable := generated_countable (enumerateCoordinates count enum)

namespace Submodel

def Domain (P : Submodel M) (x : Germ) : Prop := ∃ e xs, P.value e xs ∧ x ∈ xs

def Expands (Q P : Submodel M) : Prop :=
  ∀ e xs, (∀ t ∈ xs, P.Domain t) → (Q.value e xs ↔ P.value e xs)

def insertAt (P : Submodel M) (e : M) (w : Word) : Value M :=
  fun x xs => P.value x xs ∨ (x=e ∧ xs=w)

noncomputable def insertWord (P : Submodel M) (count : CountableIndex M) (e : M) (w : Word)
    (nonempty_word : w ≠ []) (trace : total w = P.trace.map e) : Submodel M :=
  fromSeeds P.trace (P.insertAt e w) count (by
    intro a
    obtain ⟨enum,surj⟩ := P.countable a
    refine ⟨fun n => if n=0 then some w else some (enum (n-1)).val, ?_⟩
    intro xs h
    rcases h with old | ⟨_,rfl⟩
    · obtain ⟨n, hn⟩ := surj ⟨xs,old⟩
      exact ⟨n+1, by simpa using congrArg (fun v : {vs // P.value a vs} => some v.val) hn⟩
    · exact ⟨0,rfl⟩) (by
    rintro _ _ (h | ⟨rfl,rfl⟩)
    · exact P.common h
    · exact trace) (by
    rintro _ _ (h | ⟨rfl,rfl⟩)
    · exact P.nonempty_words h
    · exact nonempty_word)

theorem word_inserted (P : Submodel M) (count : CountableIndex M) (e : M) (w : Word) (ne ht) :
    (P.insertWord count e w ne ht).value e w := Generated.given (Or.inr ⟨rfl,rfl⟩)

theorem old_inserted (P : Submodel M) (count : CountableIndex M) (e : M) (w : Word) (ne ht)
    {a v} (h : P.value a v) : (P.insertWord count e w ne ht).value a v :=
  Generated.given (Or.inl h)

variable [MonoidLaws M]

/-- In the separation construction, a new word at e cannot alter any
value at an index f for which e is not a summand. This is proved
inductively through all closure rules, including duplication. -/
theorem unchanged_away (P : Submodel M) (count : CountableIndex M) (e : M) (w : Word) (ne ht)
    (f : M) (notBelow : ¬ ∃ r, e+r=f) : (P.insertWord count e w ne ht).value f = P.value f := by
  funext xs
  apply propext
  refine ⟨?_, P.old_inserted count e w ne ht⟩
  intro d
  let Safe : Value M := fun a u => (∃ r, e+r=a) ∨ P.value a u
  have safe : Closed P.trace.map Safe := {
    single := fun a => Or.inr (P.closed.single a)
    subadd := by
      rintro a b _ ⟨cols, ha, hb, rfl⟩
      rcases ha with ⟨r,hr⟩ | ha
      · exact Or.inl ⟨r+b, (MonoidLaws.add_assoc _ _ _).symm.trans (congrArg (·+b) hr)⟩
      rcases hb with ⟨r,hr⟩ | hb
      · exact Or.inl ⟨r+a, (MonoidLaws.add_assoc _ _ _).symm.trans
          ((congrArg (·+a) hr).trans (MonoidLaws.add_comm _ _))⟩
      · exact Or.inr (P.closed.subadd ⟨cols,ha,hb,rfl⟩)
    collect := fun h parts hne p => h.imp_right (fun h => P.closed.collect h parts hne p)
    duplicate := fun h => h.imp_right (fun h => P.closed.duplicate h) }
  have contains {a v} (h : P.insertAt e w a v) : Safe a v := by
    rcases h with ho | ⟨rfl,rfl⟩
    · exact Or.inr ho
    · exact Or.inl ⟨0,MonoidLaws.add_zero _⟩
  exact (least safe contains d).resolve_left notBelow

end Submodel

/-- The duplicated-full-trace seed used in the supplied paper. -/
noncomputable def initial (M : Type) [Add M] [Zero M] [MonoidLaws M] : Submodel M where
  trace := ⟨InitialSubmodel.trace,InitialSubmodel.trace_zero,InitialSubmodel.trace_add, by
    intro a h
    apply Classical.byContradiction
    intro ha
    exact InitialSubmodel.w_ne_zero ((InitialSubmodel.trace_positive ha).symm.trans h)⟩
  value := InitialSubmodel.Value
  closed := ⟨InitialSubmodel.single, InitialSubmodel.subadditive,
    fun h => InitialSubmodel.collect h, InitialSubmodel.duplicate⟩
  common h := h.2.2
  nonempty_words h := h.1
  countable := InitialSubmodel.countable

/-- The germ of the sequence 1,2,3,... is a concrete third-kind trace
outside the old domain {0,w}. Its value at ω is ω. -/
def freshTrace : DoubleTrace :=
  .values (fun k => k.map Nat.succ)

theorem fresh_admissible : freshTrace.Admissible := by
  refine Or.inr (Or.inr ⟨rfl, ?_⟩)
  intro bound
  exact ⟨bound, fun k hk => ⟨k+1, by omega, rfl⟩⟩

theorem fresh_ne_zero : DoubleTrace.germ freshTrace ≠ 0 := by
  intro h
  obtain ⟨n,hn⟩ := Quotient.exact h
  have hn := hn n (Nat.le_refl n)
  change some (n+1) = some 0 at hn
  cases hn

theorem fresh_ne_full : DoubleTrace.germ freshTrace ≠ InitialSubmodel.w := by
  intro h
  obtain ⟨n,hn⟩ := Quotient.exact h
  have hn := hn n (Nat.le_refl n)
  change some (n+1) = none at hn
  cases hn

/-- A concrete full separation extension (the seed case of 2.19.2).
Every tuple over the old domain retains its old membership. The new pair
has two nonzero traces and distinguishes e from any f not above e. -/
theorem initial_separation [MonoidLaws M] (count : CountableIndex M) {e f : M}
    (hn : ¬ ∃ r, e+r=f) :
    ∃ Q : Submodel M, Q.Expands (initial M) ∧
      Q.value e [DoubleTrace.germ freshTrace, InitialSubmodel.w] ∧
      ¬ Q.value f [DoubleTrace.germ freshTrace, InitialSubmodel.w] := by
  have he : e ≠ 0 := by rintro rfl; exact hn ⟨f,MonoidLaws.zero_add _⟩
  let v := DoubleTrace.germ freshTrace
  let w := [v,InitialSubmodel.w]
  have ne : w ≠ [] := by simp [w]
  have sum : total w = (initial M).trace.map e := by
    change v+(InitialSubmodel.w+0) = InitialSubmodel.trace e
    rw [MonoidLaws.add_zero, InitialSubmodel.trace_positive he]
    exact (DoubleTrace.germ_add _ _).symm.trans (congrArg _ (DoubleTrace.plus_full freshTrace))
  let Q := (initial M).insertWord count e w ne sum
  refine ⟨Q, ?_, (initial M).word_inserted count e w ne sum, ?_⟩
  · intro a word old
    refine ⟨fun h => ⟨Q.nonempty_words h, ?_, Q.common h⟩, (initial M).old_inserted count e w ne sum⟩
    intro t ht
    obtain ⟨g,z,hz,htz⟩ := old t ht
    exact hz.2.1 t htz
  · intro h
    change ((initial M).insertWord count e w ne sum).value f w at h
    rw [(initial M).unchanged_away count e w ne sum f hn] at h
    have bit := h.2.1 v (by simp [w])
    exact bit.elim fresh_ne_zero fresh_ne_full

/-- Expansion across a pure extension uses the original coordinate domain
when testing membership, as in Pierce 2.16.1. -/
def Submodel.ExpandsAlong {U V : CountableMonoid} (i : PureEmbedding U.Carrier V.Carrier)
    (P : Submodel U.Carrier) (Q : Submodel V.Carrier) : Prop :=
  ∀ e w, (∀ t ∈ w, P.Domain t) → (Q.value (i.toFun e) w ↔ P.value e w)

private theorem initial_trace_map {U V : CountableMonoid} (i : PureEmbedding U.Carrier V.Carrier)
    (a : U.Carrier) : InitialSubmodel.trace (i.toFun a) = InitialSubmodel.trace a := by
  by_cases h : a = 0
  · subst a; rw [i.map_zero, InitialSubmodel.trace_zero, InitialSubmodel.trace_zero]
  · rw [InitialSubmodel.trace_positive h, InitialSubmodel.trace_positive (i.map_ne_zero h)]

theorem initial_expands {U V : CountableMonoid} (i : PureEmbedding U.Carrier V.Carrier) :
    Submodel.ExpandsAlong i (initial U.Carrier) (initial V.Carrier) := by
  intro a w _
  change (_ ∧ _ ∧ total w = InitialSubmodel.trace (i.toFun a)) ↔ _
  rw [initial_trace_map i]
  rfl

def splitInclusion {U : CountableMonoid} (e : U.Carrier) :
    PureEmbedding U.Carrier (SpecialSplit.Extension U.Carrier e) where
  toFun := SpecialSplit.embed e
  injective := SpecialSplit.embed_injective e
  map_add := SpecialSplit.embed_add e
  map_zero := SpecialSplit.embed_zero e
  pure h := (SpecialSplit.pure e h).elim fun x hx => ⟨x,hx.symm⟩

def splitSpace (U : CountableMonoid) (e : U.Carrier) (ne : e ≠ 0) : CountableMonoid where
  Carrier := SpecialSplit.Extension U.Carrier e
  laws := SpecialSplit.extensionLaws e ne
  countable := SpecialSplit.countable e U.countable

theorem split_generated (U : CountableMonoid) (e : U.Carrier) (ne : e ≠ 0)
    (gen : SpecialGenerated U.Carrier) : SpecialGenerated (splitSpace U e ne).Carrier := by
  letI := SpecialSplit.extensionLaws e ne
  intro x
  change SpecialSum (x : SpecialSplit.Extension U.Carrier e)
  rw [SpecialSplit.generated e x]
  exact (((gen x.old).map (splitInclusion e)).add
    ((SpecialSum.ofSpecial (SpecialSplit.first_special e)).copies x.offset.toNat)).add
    ((SpecialSum.ofSpecial (SpecialSplit.second_special e)).copies (-x.offset).toNat)

private theorem sum_bit (xs : Word) (h : ∀ t ∈ xs, InitialSubmodel.Bit t) :
    InitialSubmodel.Bit (total xs) := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons t ts ih =>
    have ht := h t (by simp)
    have hr := ih (fun a ha => h a (by simp [ha]))
    change InitialSubmodel.Bit (t + total ts)
    rcases ht with rfl | rfl <;> rcases hr with he | he <;>
      simp [he,InitialSubmodel.Bit, MonoidLaws.zero_add, MonoidLaws.add_zero,
        InitialSubmodel.w_add_w]

private theorem split_bits (w : Word) (U : CountableMonoid) (e : U.Carrier)
    (bits : ∀ t ∈ w, InitialSubmodel.Bit t) (sum : total w = InitialSubmodel.trace e) :
    ∃ V : CountableMonoid, ∃ i : PureEmbedding U.Carrier V.Carrier,
      (SpecialGenerated U.Carrier → SpecialGenerated V.Carrier) ∧
      ∃ parts : List V.Carrier, total parts = i.toFun e ∧ parts.map InitialSubmodel.trace = w := by
  induction w generalizing U with
  | nil =>
    have he : e = 0 := (initial U.Carrier).trace.reflectZero e sum.symm
    exact ⟨U, PureEmbedding.id _, id, [], he.symm, rfl⟩
  | cons a w ih =>
    have tailBits : ∀ t ∈ w, InitialSubmodel.Bit t := fun t ht => bits t (by simp [ht])
    rcases bits a (by simp) with ha | ha
    · subst a
      obtain ⟨V, i, gen, vs, hsum, heq⟩ :=
        ih U e tailBits (by simpa only [total,MonoidLaws.zero_add] using sum)
      refine ⟨V,i,gen,0::vs, ?_, ?_⟩
      · exact (MonoidLaws.zero_add _).trans hsum
      · simp only [List.map_cons,InitialSubmodel.trace_zero,heq]
    · subst a
      have tw := sum_bit w tailBits
      have top : InitialSubmodel.trace e = InitialSubmodel.w := by
        rcases tw with ht | ht <;>
          simpa only [total,ht,MonoidLaws.add_zero,InitialSubmodel.w_add_w] using sum.symm
      have ne : e ≠ 0 := by
        rintro rfl
        exact InitialSubmodel.w_ne_zero (top.symm.trans InitialSubmodel.trace_zero)
      rcases tw with hz | hw
      · obtain ⟨V,i,gen,vs,hsum,heq⟩ :=
          ih U 0 tailBits (hz.trans InitialSubmodel.trace_zero.symm)
        refine ⟨V,i,gen,i.toFun e :: vs, ?_, ?_⟩
        · change i.toFun e + total vs = _
          rw [hsum,i.map_zero,MonoidLaws.add_zero]
        · simp only [List.map_cons,initial_trace_map i,top,heq]
      · let T := splitSpace U e ne
        let j : PureEmbedding U.Carrier T.Carrier := splitInclusion e
        let u : T.Carrier := SpecialSplit.first e
        let v : T.Carrier := SpecialSplit.second e
        have hu : u ≠ 0 := SpecialSplit.first_ne_zero e
        have hv : v ≠ 0 := SpecialSplit.second_ne_zero e
        have hj : j.toFun e = u+v := SpecialSplit.split_element e
        obtain ⟨V,i,gen,vs,hsum,heq⟩ :=
          ih T v tailBits (hw.trans (InitialSubmodel.trace_positive hv).symm)
        refine ⟨V,i.comp j,fun genU => gen (split_generated U e ne genU), i.toFun u :: vs, ?_, ?_⟩
        · change i.toFun u + total vs = i.toFun (j.toFun e)
          rw [hsum,hj,i.map_add]
        · simp only [List.map_cons,InitialSubmodel.trace_positive (i.map_ne_zero hu),heq]

/-- At the initial submodel, every permitted finite trace tuple is realized
in a countable pure extension. Each new stage again has the initial
submodel, whose restriction is literally the old assignment. Iterating
the signed elementary split handles any finite number of nonzero entries. -/
theorem initial_split (U : CountableMonoid) (e : U.Carrier) (w : Word)
    (h : (initial U.Carrier).value e w) :
    ∃ V : CountableMonoid, ∃ i : PureEmbedding U.Carrier V.Carrier,
      (SpecialGenerated U.Carrier → SpecialGenerated V.Carrier) ∧
      Submodel.ExpandsAlong i (initial U.Carrier) (initial V.Carrier) ∧
      ∃ parts : List V.Carrier, total parts = i.toFun e ∧
        parts.map (initial V.Carrier).trace.map = w := by
  obtain ⟨V,i,gen,hs⟩ := split_bits w U e h.2.1 h.2.2
  exact ⟨V,i,gen,initial_expands i,hs⟩

end FaithfulBorel.RigidKetonen.PierceSubmodels

namespace FaithfulBorel.RigidKetonen.PierceSubmodels

open DecompositionProfiles (total)
open DoubleTrace (Germ)

variable {M : Type} [Add M] [Zero M] {P : Submodel M}

/-- A map on the enlarged coordinate domain. It fixes the old coordinates,
respects finite sums and preserves the distinguished full trace. -/
structure Substitution (P : Submodel M) where
  supported : Germ → Prop
  old : ∀ {t}, P.Domain t → supported t
  project : Germ → Germ
  fix_old : ∀ {t}, P.Domain t → project t = t
  zero_supported : supported 0
  add_supported : ∀ {a b}, supported a → supported b → supported (a+b)
  map_zero : project 0 = 0
  map_add : ∀ {a b}, supported a → supported b → project (a+b) = project a + project b
  map_full : project InitialSubmodel.w = InitialSubmodel.w

namespace Substitution
variable (R : Substitution P)

private theorem sum_supported (xs : Word) (h : ∀ t ∈ xs, R.supported t) : R.supported (total xs) := by
  induction xs with
  | nil => exact R.zero_supported
  | cons x xs ih => exact R.add_supported (h x (by simp)) (ih fun t ht => h t (by simp [ht]))

private theorem project_sum (xs : Word) (h : ∀ t ∈ xs, R.supported t) :
    R.project (total xs) = total (xs.map R.project) := by
  induction xs with
  | nil => exact R.map_zero
  | cons x xs ih =>
    have tail : ∀ t ∈ xs, R.supported t := fun t ht => h t (by simp [ht])
    exact (R.map_add (h x (by simp)) (R.sum_supported xs tail)).trans
      (congrArg (R.project x + ·) (ih tail))

private theorem old_word {e xs} (h : P.value e xs) :
    xs.map R.project = xs := by
  change xs.map R.project = _
  calc
    _ = xs.map id := List.map_congr_left (fun a ha => R.fix_old ⟨e,xs,h,ha⟩)
    _ = xs := List.map_id _

private theorem mapped_flatten (parts : List Word) :
    (parts.map (List.map R.project)).flatten = parts.flatten.map R.project := by
  induction parts with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]

/-- Every derivation in the enlarged closure projects to an old derivation.
The proof handles coordinate sums, arbitrary collection, and duplication. -/
theorem interpreted {seed : Value M}
    (seed_ok : ∀ {e xs}, seed e xs → (∀ t ∈ xs, R.supported t) ∧ P.value e (xs.map R.project))
    {e xs} (d : Generated P.trace.map seed e xs) :
    (∀ t ∈ xs, R.supported t) ∧ P.value e (xs.map R.project) := by
  induction d with
  | single x =>
    have old := P.closed.single x
    refine ⟨fun t ht => R.old ⟨x,_,old,ht⟩, ?_⟩
    rw [R.old_word old]
    exact old
  | given h => exact seed_ok h
  | sum cols _ _ ihu ihv =>
    have a (c : Germ × Germ) (h : c ∈ cols) := ihu.1 c.1 (List.mem_map.mpr ⟨c,h,rfl⟩)
    have b (c : Germ × Germ) (h : c ∈ cols) := ihv.1 c.2 (List.mem_map.mpr ⟨c,h,rfl⟩)
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
      exact R.add_supported (a c hc) (b c hc)
    · apply P.closed.subadd
      refine ⟨cols.map (fun c => (R.project c.1, R.project c.2)), ?_, ?_, ?_⟩
      · simpa only [List.map_map,Function.comp_def] using ihu.2
      · simpa only [List.map_map,Function.comp_def] using ihv.2
      · simp only [List.map_map,Function.comp_def]
        exact List.map_congr_left (fun c hc => (R.map_add (a c hc) (b c hc)).symm)
  | collect parts ne perm _ ih =>
    have letters (p) (hp : p ∈ parts) : ∀ t ∈ p, R.supported t := fun t ht =>
      ih.1 t (perm.mem_iff.mp (List.mem_flatten.mpr ⟨p,hp,ht⟩))
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      exact R.sum_supported p (letters p hp)
    · have mapped := P.closed.collect ih.2 (parts.map (List.map R.project)) (by simpa using ne)
          (R.mapped_flatten parts ▸ perm.map R.project)
      have eq : (parts.map (List.map R.project)).map total = (parts.map total).map R.project := by
        simp only [List.map_map,Function.comp_def]
        exact List.map_congr_left (fun p hp => (R.project_sum p (letters p hp)).symm)
      exact eq ▸ mapped
  | duplicate _ ih =>
    refine ⟨fun t ht => ih.1 t (by simpa using ht), ?_⟩
    have old := ih.2
    simp only [List.map_cons,R.map_full] at old ⊢
    exact P.closed.duplicate old

/-- When the marked pair projects to an old word, the inclusion on the old
domain is an expansion in the precise sense of Definition 2.16.1. -/
theorem insert_expands {e w} (count : CountableIndex M) (ne ht)
    (allowed : ∀ t ∈ w, R.supported t) (old : P.value e (w.map R.project)) :
    (P.insertWord count e w ne ht).Expands P := by
  intro g word old_coords
  refine ⟨?_, P.old_inserted count e w ne ht⟩
  intro h
  have seed {a xs} (s : P.insertAt e w a xs) :
      (∀ t ∈ xs, R.supported t) ∧ P.value a (xs.map R.project) := by
    rcases s with u | ⟨rfl,rfl⟩
    · exact ⟨fun t ht => R.old ⟨a,xs,u,ht⟩, (R.old_word u).symm ▸ u⟩
    · exact ⟨allowed,old⟩
  have hm := (R.interpreted seed h).2
  have eq : word.map R.project = word := by
    calc
      _ = word.map id := List.map_congr_left (fun t ht => R.fix_old (old_coords t ht))
      _ = word := List.map_id _
  exact eq ▸ hm

end Substitution
end FaithfulBorel.RigidKetonen.PierceSubmodels

namespace FaithfulBorel.RigidKetonen.PierceSubmodels

open DoubleTrace (Germ)
open DecompositionProfiles (total)

namespace FullMarker

/-- Maximum of the finite natural values of the first n+1 old functions
at coordinate k. An infinite value does not contribute to the maximum. -/
private def envelope (old : Nat → DoubleTrace) (k : Nat) : Nat → Nat
  | 0 => ((old 0).atNat k).getD 0
  | n+1 => max (envelope old k n) (((old (n+1)).atNat k).getD 0)

private theorem le_envelope (old : Nat → DoubleTrace) (k : Nat) {i n : Nat} (hi : i ≤ n) :
    ((old i).atNat k).getD 0 ≤ envelope old k n := by
  induction n with
  | zero =>
    have h : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ n ih =>
    by_cases h : i ≤ n
    · exact Nat.le_trans (ih h) (Nat.le_max_left _ _)
    · have h' : i = n+1 := by omega
      subst i; exact Nat.le_max_right _ _

private def bound (old : Nat → DoubleTrace) (k : Nat) := envelope old k k + 1
private def modulus (old : Nat → DoubleTrace) (k : Nat) := (k+2)*bound old k

private def reduceRaw (old : Nat → DoubleTrace) (a : DoubleTrace) : DoubleTrace :=
  .values (fun k => match k with
    | none => none
    | some j => (a.atNat j).map (· % modulus old j))

private def reduce (old : Nat → DoubleTrace) : Germ → Germ :=
  Quotient.lift (fun a => DoubleTrace.germ (reduceRaw old a)) (by
    rintro a b ⟨n,h⟩
    exact Quotient.sound ⟨n,fun k hk => congrArg (Option.map (·%modulus old k)) (h k hk)⟩)

private theorem fix_old (old : Nat → DoubleTrace) (i : Nat) :
    reduce old (DoubleTrace.germ (old i)) = DoubleTrace.germ (old i) := by
  apply Quotient.sound
  refine ⟨i, fun k hk => ?_⟩
  change ((old i).atNat k).map (·%modulus old k) = (old i).atNat k
  have hv := le_envelope old k hk
  cases he : (old i).atNat k with
  | none => rfl
  | some v =>
    rw [he] at hv
    have small : v < bound old k := Nat.lt_succ_of_le hv
    have bigger : bound old k ≤ modulus old k := Nat.le_mul_of_pos_left _ (by omega)
    exact congrArg some (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small bigger))

private def Bounded (old : Nat → DoubleTrace) (a : DoubleTrace) : Prop :=
  ∃ c n : Nat, ∀ k ≥ n, ∀ v, a.atNat k = some v → v % modulus old k ≤ c * bound old k

private def Supported (old : Nat → DoubleTrace) (a : Germ) : Prop :=
  ∃ t : DoubleTrace, DoubleTrace.germ t = a ∧ Bounded old t

private theorem supported_old (old : Nat → DoubleTrace) (i : Nat) :
    Supported old (DoubleTrace.germ (old i)) := by
  refine ⟨old i,rfl,1,i,?_⟩
  intro k hk v hv
  have le := le_envelope old k hk
  rw [hv] at le
  have h : v ≤ bound old k := Nat.le_trans le (Nat.le_succ _)
  simpa using Nat.le_trans (Nat.mod_le v _) h

private theorem bounded_add {old : Nat → DoubleTrace} {a b : DoubleTrace} (ha : Bounded old a)
    (hb : Bounded old b) : Bounded old (DoubleTrace.plus a b) ∧
    reduce old (DoubleTrace.germ (DoubleTrace.plus a b)) =
      reduce old (DoubleTrace.germ a) + reduce old (DoubleTrace.germ b) := by
  obtain ⟨p,np,hp⟩ := ha
  obtain ⟨q,nq,hq⟩ := hb
  let N := max (max np nq) (p+q)
  have calcSum (k : Nat) (hk : N ≤ k) (a' b' : Nat)
      (A : a.atNat k = some a') (B : b.atNat k = some b') :
      (a'+b') % modulus old k = a' % modulus old k + b' % modulus old k ∧
      (a'+b') % modulus old k ≤ (p+q)*bound old k := by
    have boundSum := Nat.add_le_add (hp k (by dsimp [N] at hk; omega) _ A)
      (hq k (by dsimp [N] at hk; omega) _ B)
    rw [← Nat.add_mul] at boundSum
    have strict : (p+q)*bound old k < modulus old k :=
      Nat.mul_lt_mul_of_pos_right (by dsimp [N] at hk; omega) (Nat.zero_lt_succ _)
    have eq := (Nat.add_mod a' b' (modulus old k)).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt boundSum strict))
    exact ⟨eq,eq ▸ boundSum⟩
  constructor
  · refine ⟨p+q,N,?_⟩
    intro k hk v h
    rw [DoubleTrace.atNat_plus] at h
    cases A : a.atNat k <;> cases B : b.atNat k <;> simp only [A,B,DoubleTrace.sumAt] at h
    all_goals first | contradiction | skip
    exact (Option.some.inj h) ▸ (calcSum k hk _ _ A B).2
  · apply Quotient.sound
    refine ⟨N,fun k hk => ?_⟩
    change ((DoubleTrace.plus a b).atNat k).map (· % modulus old k) =
      (DoubleTrace.plus (reduceRaw old a) (reduceRaw old b)).atNat k
    rw [DoubleTrace.atNat_plus,DoubleTrace.atNat_plus]
    change (DoubleTrace.sumAt (a.atNat k) (b.atNat k)).map _ =
      DoubleTrace.sumAt ((a.atNat k).map _) ((b.atNat k).map _)
    cases A : a.atNat k <;> cases B : b.atNat k <;> first | rfl | skip
    exact congrArg some (calcSum k hk _ _ A B).1

private def markerRaw (old : Nat → DoubleTrace) : DoubleTrace :=
  .values (fun k => k.map (modulus old))

private theorem marker_admissible (old : Nat → DoubleTrace) : (markerRaw old).Admissible := by
  refine Or.inr (Or.inr ⟨rfl,?_⟩)
  intro m
  refine ⟨m,fun k hk => ⟨modulus old k, ?_,rfl⟩⟩
  exact Nat.le_trans (by omega : m ≤ k+2) (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))

private theorem marker_zero (old : Nat → DoubleTrace) :
    reduce old (DoubleTrace.germ (markerRaw old)) = 0 :=
  Quotient.sound ⟨0,fun k _ => congrArg some (Nat.mod_self (modulus old k))⟩

private theorem marker_ne_zero (old : Nat → DoubleTrace) :
    DoubleTrace.germ (markerRaw old) ≠ 0 := by
  intro eq
  obtain ⟨n,hn⟩ := Quotient.exact eq
  have h := Option.some.inj (hn n (Nat.le_refl n))
  change modulus old n = 0 at h
  exact (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))) h

private theorem marker_supported (old : Nat → DoubleTrace) :
    Supported old (DoubleTrace.germ (markerRaw old)) := by
  refine ⟨markerRaw old,rfl,0,0,?_⟩
  intro k _ v hv
  have eq : modulus old k = v := Option.some.inj hv
  subst v
  simp only [Nat.mod_self,Nat.zero_mul,Nat.le_refl]

private theorem support_full (old : Nat → DoubleTrace) : Supported old InitialSubmodel.w := by
  refine ⟨.full,rfl,0,0,?_⟩
  intro k _ v hv
  cases hv

/-- Simultaneously fix every old trace coordinate while killing a new
nonzero admissible trace. At coordinate k, reduction is modulo a multiple
of the largest finite entry in the first k+1 old functions. The factor k+2
ensures additivity on all finite sums of supported coordinates. -/
theorem fresh_substitution {M : Type} [Add M] [Zero M] (P : Submodel M) (count : CountableIndex M) :
    ∃ R : Substitution P, ∃ t : DoubleTrace.LevelZero, DoubleTrace.germ t.val ≠ 0 ∧
      R.supported (DoubleTrace.germ t.val) ∧ R.supported InitialSubmodel.w ∧ R.project (DoubleTrace.germ t.val) = 0 := by
  classical
  let C := enumerateCoordinates (τ := P.trace.map) (seed := P.value) count (by
    intro e
    obtain ⟨enum,hs⟩ := P.countable e
    exact ⟨fun n => some (enum n).val, fun xs hx => (hs ⟨xs,hx⟩).elim fun n hn =>
      ⟨n,congrArg (fun v : {w // P.value e w} => some v.val) hn⟩⟩)
  let old (n : Nat) : DoubleTrace := (Quotient.exists_rep (C.atom n)).choose
  have rep (n : Nat) : DoubleTrace.germ (old n) = C.atom n := (Quotient.exists_rep (C.atom n)).choose_spec
  have orig {t} (ht : P.Domain t) : ∃ n, DoubleTrace.germ (old n) = t := by
    obtain ⟨e,xs,he,hm⟩ := ht
    obtain ⟨n, hn⟩ := C.letter he t hm
    exact ⟨n, (rep n).trans hn⟩
  let R : Substitution P := {
    supported := Supported old
    old := fun h => (orig h).elim fun n hn => hn ▸ supported_old old n
    project := reduce old
    fix_old := by intro t h; obtain ⟨n,rfl⟩ := orig h; exact fix_old old n
    zero_supported := ⟨.identity,rfl,0,0,by
      intro k _ v hv; have eq : 0 = v := Option.some.inj hv
      subst v; simp⟩
    add_supported := by
      rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
      exact ⟨DoubleTrace.plus a b,rfl,(bounded_add ha hb).1⟩
    map_zero := Quotient.sound ⟨0,fun k _ => congrArg some (Nat.zero_mod _)⟩
    map_add := by
      rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
      exact (bounded_add ha hb).2
    map_full := Quotient.sound ⟨0,fun _ _ => rfl⟩ }
  exact ⟨R,⟨markerRaw old,marker_admissible old⟩,marker_ne_zero old,
    marker_supported old,support_full old,marker_zero old⟩

/-- The full-trace case of Pierce 2.19.2 for an arbitrary countable
submodel. The new pair persists at e, and old-domain tuples are reflected
at every element, including those which have e as a summand. -/
theorem separate {M : Type} [Add M] [Zero M] [MonoidLaws M] (P : Submodel M)
    (count : CountableIndex M) {e f : M} (full : P.trace.map e = InitialSubmodel.w)
    (hn : ¬ ∃ r, e+r=f) :
    ∃ Q : Submodel M, Q.Expands P ∧ ∃ t : DoubleTrace.LevelZero,
      DoubleTrace.germ t.val ≠ 0 ∧ Q.value e [DoubleTrace.germ t.val,InitialSubmodel.w] ∧
      ¬ Q.value f [DoubleTrace.germ t.val,InitialSubmodel.w] := by
  obtain ⟨R,t,hpos,hs,hw,hzero⟩ := fresh_substitution P count
  let word := [DoubleTrace.germ t.val,InitialSubmodel.w]
  have nonempty : word ≠ [] := by simp [word]
  have trace : total word = P.trace.map e := by
    change DoubleTrace.germ t.val + (InitialSubmodel.w+0) = _
    rw [full,MonoidLaws.add_zero]
    exact (DoubleTrace.germ_add _ _).symm.trans (congrArg _ (DoubleTrace.plus_full t.val))
  have original : P.value e [0, InitialSubmodel.w] := by
    have h := P.closed.single e
    rw [full] at h
    have h' := P.closed.collect h [[],[InitialSubmodel.w]] (by simp) (by simp)
    simpa only [List.map_cons,List.map_nil,total,MonoidLaws.add_zero] using h'
  let Q := P.insertWord count e word nonempty trace
  have expansion : Q.Expands P := R.insert_expands count nonempty trace (by
    intro x hx
    have hx' : x = DoubleTrace.germ t.val ∨ x = InitialSubmodel.w := by simpa [word] using hx
    exact hx'.elim (fun h => h ▸ hs) (fun h => h ▸ hw)) (by
    simpa only [word,List.map_cons,hzero,R.map_full,List.map_nil] using original)
  refine ⟨Q,expansion,t,hpos,P.word_inserted count e word nonempty trace,?_⟩
  intro h
  change (P.insertWord count e word nonempty trace).value f word at h
  rw [P.unchanged_away count e word nonempty trace f hn] at h
  have fix := R.fix_old (t := DoubleTrace.germ t.val) ⟨f,word,h,by simp [word]⟩
  exact hpos (fix.symm.trans hzero)

end FullMarker
end FaithfulBorel.RigidKetonen.PierceSubmodels

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.IndependentSplit

open DoubleTrace (Germ)

/-- Natural-valued representatives at the finite coordinates. -/
def raw (u : Nat → Nat) : DoubleTrace := .values (fun k => k.map u)
def natGerm (u : Nat → Nat) := DoubleTrace.germ (raw u)
def TendsToInfinity (u : Nat → Nat) : Prop := ∀ n : Nat, ∃ k, ∀ j ≥ k, n ≤ u j

theorem natGerm_eq {u v : Nat → Nat} :
    natGerm u = natGerm v ↔ ∃ n : Nat, ∀ k ≥ n, u k = v k := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Quotient.exact h
    exact ⟨n,fun k hk => Option.some.inj (hn k hk)⟩
  · rintro ⟨n,hn⟩
    exact Quotient.sound ⟨n,fun k hk => congrArg some (hn k hk)⟩

theorem natGerm_add (u v : Nat → Nat) :
    natGerm (fun k => u k + v k) = natGerm u + natGerm v := Quotient.sound ⟨0,fun _ _ => rfl⟩

theorem natGerm_ne_full (u : Nat → Nat) : natGerm u ≠ InitialSubmodel.w := by
  intro eq
  obtain ⟨n,hn⟩ := Quotient.exact eq
  have h := hn n (Nat.le_refl n)
  change some (u n) = none at h
  cases h

theorem genuine (u : Nat → Nat) (h : TendsToInfinity u) : (raw u).Admissible := by
  refine Or.inr (Or.inr ⟨rfl,?_⟩)
  intro n
  obtain ⟨k,hk⟩ := h n
  exact ⟨k,fun j hj => ⟨u j,hk j hj,rfl⟩⟩

theorem positive {u : Nat → Nat} (h : TendsToInfinity u) : natGerm u ≠ 0 := by
  intro eq
  obtain ⟨n,hn⟩ := Quotient.exact eq
  obtain ⟨m,hm⟩ := h 1
  have bad : u (max n m) = 0 := Option.some.inj (hn _ (Nat.le_max_left _ _))
  have pos := hm _ (Nat.le_max_right n m)
  omega

theorem decompose_genuine (x : DoubleTrace.LevelZero) :
    DoubleTrace.germ x.val = InitialSubmodel.w ∨
    DoubleTrace.germ x.val = 0 ∨
    ∃ u, natGerm u = DoubleTrace.germ x.val ∧ TendsToInfinity u := by
  obtain ⟨x,h⟩ := x
  cases x with
  | identity => exact Or.inr (Or.inl rfl)
  | values f =>
    rcases h with finite | ⟨_,n,full⟩ | ⟨_,diverges⟩
    · exact Or.inr (Or.inl (DoubleTrace.germ_of_finite finite))
    · exact Or.inl (Quotient.sound ⟨n,full⟩)
    · let u (k : Nat) := (f (some k)).getD 0
      obtain ⟨n, hn⟩ := diverges 0
      refine Or.inr (Or.inr ⟨u,Quotient.sound ⟨n,?_⟩,?_⟩)
      · intro k hk
        obtain ⟨v,_,hv⟩ := hn k hk
        change some ((f (some k)).getD 0) = f (some k)
        simp only [hv,Option.getD_some]
      · intro b
        obtain ⟨m,hm⟩ := diverges b
        refine ⟨m,fun k hk => ?_⟩
        obtain ⟨v,hv,he⟩ := hm k hk
        simpa only [u,he,Option.getD_some] using hv

/-- A finite sum of old functions and copies of the two new coordinates. -/
structure Expression where
  atoms : List Nat
  left : Nat
  right : Nat

private def listCode : List Nat → Nat
  | [] => 0
  | n::ns => SpecialSplit.pairCode n (listCode ns) + 1

private theorem listCode_inj {xs ys : List Nat} (h : listCode xs = listCode ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [listCode]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listCode] at h
    | cons y ys =>
      obtain ⟨rfl,h'⟩ := SpecialSplit.pairCode_injective (Nat.succ.inj h)
      exact congrArg (x::·) (ih h')

private def exprCode (x : Expression) :=
  SpecialSplit.pairCode (listCode x.atoms) (SpecialSplit.pairCode x.left x.right)

private theorem exprCode_inj {x y : Expression} (h : exprCode x = exprCode y) : x=y := by
  obtain ⟨a,bc⟩ := SpecialSplit.pairCode_injective h
  obtain ⟨b,c⟩ := SpecialSplit.pairCode_injective bc
  have a := listCode_inj a
  cases x; cases y; cases a; cases b; cases c; rfl

private def key (x y : Expression) (n : Nat) :=
  SpecialSplit.pairCode (SpecialSplit.pairCode (exprCode x) (exprCode y)) n

private theorem key_inj {x y z t : Expression} {n m} (h : key x y n = key z t m) : x=z ∧ y=t := by
  obtain ⟨h',_⟩ := SpecialSplit.pairCode_injective h
  obtain ⟨hx,hy⟩ := SpecialSplit.pairCode_injective h'
  exact ⟨exprCode_inj hx,exprCode_inj hy⟩

private theorem pair_large (a b : Nat) : b ≤ SpecialSplit.pairCode a b := by
  induction a with
  | zero => simp only [SpecialSplit.pairCode]; omega
  | succ a ih => simp only [SpecialSplit.pairCode]; omega

private noncomputable def scheduled (k : Nat) : Expression × Expression := by
  classical
  exact if h : ∃ p : Expression × Expression, ∃ n, key p.1 p.2 n = k then h.choose
    else (⟨[],0,0⟩,⟨[],0,0⟩)

private theorem scheduled_key (x y : Expression) (n) : scheduled (key x y n) = (x,y) := by
  have h : ∃ p : Expression × Expression, ∃ m, key p.1 p.2 m = key x y n := ⟨(x,y),n,rfl⟩
  obtain ⟨m,hm⟩ := h.choose_spec
  have e := key_inj hm
  simpa only [scheduled,dif_pos h] using Prod.ext e.1 e.2

def original (old : Nat → Nat → Nat) (x : Expression) (k : Nat) :=
  (x.atoms.map (fun i => old i k)).sum

def evaluate (old : Nat → Nat → Nat) (a : Nat → Nat) (x : Expression) (k v : Nat) :=
  original old x k + x.left*v + x.right*(a k-v)

/-- At one fixed coordinate, two possible values v,v+1 cannot both give
the same totals to expressions with different signed coefficients. -/
private theorem at_most_one_root (old : Nat → Nat → Nat) (a : Nat → Nat) (x y : Expression)
    (k v) (room : v+1 ≤ a k)
    (h : evaluate old a x k v = evaluate old a y k v)
    (j : evaluate old a x k (v+1) = evaluate old a y k (v+1)) :
    x.left + y.right = y.left + x.right := by
  have sub : a k-v = (a k-(v+1))+1 := by omega
  simp only [evaluate, sub, Nat.mul_succ] at h
  simp only [evaluate,Nat.mul_succ] at j
  omega

/-- Choose a midpoint of a(k), with a possible unit perturbation. Every
ordered pair of expressions is scheduled arbitrarily late. At its own
coordinates a pair with unequal signed coefficients is distinguished. -/
noncomputable def leftPart (old : Nat → Nat → Nat) (a : Nat → Nat) (k : Nat) : Nat :=
  let v := a k / 2
  let p := scheduled k
  if 2 ≤ a k ∧ evaluate old a p.1 k v = evaluate old a p.2 k v then v+1 else v

noncomputable def rightPart (old : Nat → Nat → Nat) (a : Nat → Nat) (k : Nat) : Nat :=
  a k - leftPart old a k

theorem left_le (old) (a) (k) : leftPart old a k ≤ a k := by
  unfold leftPart
  dsimp only
  split <;> omega

theorem parts_sum (old) (a) (k) : leftPart old a k + rightPart old a k = a k := by
  have := left_le old a k
  unfold rightPart
  omega

theorem parts_positive (old : Nat → Nat → Nat) {a : Nat → Nat} (h : TendsToInfinity a) :
    TendsToInfinity (leftPart old a) ∧ TendsToInfinity (rightPart old a) := by
  have bound (n : Nat) : ∃ N, ∀ k ≥ N, n ≤ leftPart old a k ∧ n ≤ rightPart old a k := by
    obtain ⟨N,hN⟩ := h (2*n+4)
    refine ⟨N,fun k hk => ?_⟩
    have large := hN k hk
    unfold rightPart leftPart
    dsimp only
    split <;> omega
  constructor <;> intro n <;> obtain ⟨N,hN⟩ := bound n
  · exact ⟨N,fun k hk => (hN k hk).1⟩
  · exact ⟨N,fun k hk => (hN k hk).2⟩

/-- Equality as germs of two generated sums forces their coefficients
of the independent perturbation to agree. -/
theorem equal_slope (old : Nat → Nat → Nat) (a : Nat → Nat) (ha : TendsToInfinity a)
    (x y : Expression)
    (eq : natGerm (fun k => evaluate old a x k (leftPart old a k)) =
          natGerm (fun k => evaluate old a y k (leftPart old a k))) :
    x.left + y.right = y.left + x.right := by
  obtain ⟨n,hn⟩ := natGerm_eq.mp eq
  obtain ⟨m,hm⟩ := ha 2
  let k := key x y (max n m)
  have bound : max n m ≤ k := pair_large _ _
  have room := hm k (by omega)
  have late := hn k (by omega)
  have sched := scheduled_key x y (max n m)
  change scheduled k = (x,y) at sched
  let v := a k / 2
  by_cases eq0 : evaluate old a x k v = evaluate old a y k v
  · have choice : leftPart old a k = v+1 := by
      change (if _ then _ else _) = _
      simp only [sched,room,true_and]
      exact if_pos eq0
    rw [choice] at late
    exact at_most_one_root old a x y k v (by dsimp [v]; omega) eq0 late
  · have choice : leftPart old a k = v := by
      change (if _ then _ else _) = _
      simp only [sched, room,true_and]
      exact if_neg eq0
    exact False.elim (eq0 (choice ▸ late))

noncomputable def actual (old : Nat → Nat → Nat) (a : Nat → Nat) (x : Expression) : Germ :=
  natGerm (fun k => evaluate old a x k (leftPart old a k))

def shadow (old : Nat → Nat → Nat) (a : Nat → Nat) (x : Expression) : Germ :=
  natGerm (fun k => original old x k + x.right*a k)

/-- Eliminating the left coordinate and replacing the right coordinate by
the entire old trace defines a function on generated germs. -/
theorem shadow_unique (old) (a) (ha : TendsToInfinity a) {x y : Expression}
    (eq : actual old a x = actual old a y) : shadow old a x = shadow old a y := by
  have slope := equal_slope old a ha x y eq
  obtain ⟨n,hn⟩ := natGerm_eq.mp eq
  apply natGerm_eq.mpr
  refine ⟨n,fun k hk => ?_⟩
  have heq := hn k hk
  have ms := congrArg (· * leftPart old a k) slope
  simp only [Nat.add_mul] at ms
  have ps := parts_sum old a k
  change original old x k + x.left*leftPart old a k + x.right*rightPart old a k =
    original old y k + y.left*leftPart old a k + y.right*rightPart old a k at heq
  change original old x k + x.right*a k = original old y k + y.right*a k
  rw [← ps,Nat.mul_add,Nat.mul_add]
  omega

def plusExpr (x y : Expression) : Expression :=
  ⟨x.atoms ++ y.atoms, x.left+y.left, x.right+y.right⟩

private theorem old_sum (old) (x y) (k) :
    original old (plusExpr x y) k = original old x k + original old y k := by
  have sum_append (u v : List Nat) : (u++v).sum = u.sum + v.sum := by
    induction u with
    | nil => simp
    | cons z u ih => simp [ih,Nat.add_assoc]
  simp [original,plusExpr,sum_append]

private theorem actual_add (old a) (x y : Expression) :
    actual old a (plusExpr x y) = actual old a x + actual old a y := by
  unfold actual
  rw [← natGerm_add]
  apply natGerm_eq.mpr
  refine ⟨0,fun k _ => ?_⟩
  simp only [evaluate,old_sum]
  simp only [plusExpr,Nat.add_mul]
  omega

private theorem shadow_add (old a) (x y : Expression) :
    shadow old a (plusExpr x y) = shadow old a x + shadow old a y := by
  unfold shadow
  rw [← natGerm_add]
  apply natGerm_eq.mpr
  refine ⟨0,fun k _ => ?_⟩
  simp only [old_sum]
  simp only [plusExpr,Nat.add_mul]
  omega

private inductive Formal where
  | full
  | finite (x : Expression)

private def Formal.plus : Formal → Formal → Formal
  | .finite x, .finite y => .finite (plusExpr x y)
  | _, _ => .full

private noncomputable def Formal.actual (old : Nat → Nat → Nat) (a : Nat → Nat) : Formal → Germ
  | .full => InitialSubmodel.w
  | .finite x => IndependentSplit.actual old a x

private def Formal.shadow (old : Nat → Nat → Nat) (a : Nat → Nat) : Formal → Germ
  | .full => InitialSubmodel.w
  | .finite x => IndependentSplit.shadow old a x

private theorem sum_full (g : Germ) : g + InitialSubmodel.w = InitialSubmodel.w := by
  induction g using Quotient.inductionOn with
  | _ t => exact (DoubleTrace.germ_add _ _).symm.trans (congrArg _ (DoubleTrace.plus_full t))

private theorem Formal.shadow_unique (old a) (ha : TendsToInfinity a) {x y : Formal}
    (h : x.actual old a = y.actual old a) : x.shadow old a = y.shadow old a := by
  cases x <;> cases y
  · rfl
  · exact False.elim (natGerm_ne_full _ h.symm)
  · exact False.elim (natGerm_ne_full _ h)
  · exact IndependentSplit.shadow_unique old a ha h

private theorem Formal.actual_add (old a) (x y : Formal) :
    (x.plus y).actual old a = x.actual old a + y.actual old a := by
  cases x <;> cases y <;> simp only [Formal.plus,Formal.actual]
  · exact (sum_full _).symm
  · rw [MonoidLaws.add_comm,sum_full]
  · exact (sum_full _).symm
  · exact IndependentSplit.actual_add _ _ _ _

private theorem Formal.shadow_add (old a) (x y : Formal) :
    (x.plus y).shadow old a = x.shadow old a + y.shadow old a := by
  cases x <;> cases y <;> simp only [Formal.plus,Formal.shadow]
  · exact (sum_full _).symm
  · rw [MonoidLaws.add_comm,sum_full]
  · exact (sum_full _).symm
  · exact IndependentSplit.shadow_add _ _ _ _

private def Supported (old : Nat → Nat → Nat) (a : Nat → Nat) (g : Germ) : Prop := ∃ x : Formal, x.actual old a = g

private noncomputable def project (old : Nat → Nat → Nat) (a : Nat → Nat) (g : Germ) : Germ := by
  classical
  exact if h : Supported old a g then h.choose.shadow old a else 0

private theorem project_actual (old a) (ha : TendsToInfinity a) (x : Formal) :
    project old a (x.actual old a) = x.shadow old a := by
  have h : Supported old a (x.actual old a) := ⟨x,rfl⟩
  simpa only [project,dif_pos h] using Formal.shadow_unique old a ha h.choose_spec

private def unitExpr (i : Nat) : Formal := .finite ⟨[i],0,0⟩
private def zeroExpr : Formal := .finite ⟨[],0,0⟩
private def leftExpr : Formal := .finite ⟨[],1,0⟩
private def rightExpr : Formal := .finite ⟨[],0,1⟩

private theorem unit_actual (old a) (i) : (unitExpr i).actual old a = natGerm (old i) := by
  apply natGerm_eq.mpr
  exact ⟨0,fun k _ => by simp [unitExpr,Formal.actual,actual,evaluate,original]⟩
private theorem unit_shadow (old a) (i) : (unitExpr i).shadow old a = natGerm (old i) := by
  apply natGerm_eq.mpr
  exact ⟨0,fun k _ => by simp [unitExpr,Formal.shadow,shadow,original]⟩
private theorem zero_actual (old a) : zeroExpr.actual old a = 0 := by
  apply Quotient.sound
  refine ⟨0,fun k _ => ?_⟩
  change some (evaluate old a ⟨[],0,0⟩ k _) = some 0
  simp [evaluate,original]
private theorem zero_shadow (old a) : zeroExpr.shadow old a = 0 := by
  apply Quotient.sound
  refine ⟨0,fun k _ => ?_⟩
  change some (original old ⟨[],0,0⟩ k + 0 * a k) = some 0
  simp [original]
private theorem left_actual (old a) : leftExpr.actual old a = natGerm (leftPart old a) := by
  apply natGerm_eq.mpr
  exact ⟨0,fun k _ => by simp [leftExpr,Formal.actual,actual,evaluate,original]⟩
private theorem left_shadow (old a) : leftExpr.shadow old a = 0 := by
  apply Quotient.sound
  refine ⟨0,fun k _ => ?_⟩
  change some (original old ⟨[],1,0⟩ k + 0 * a k) = some 0
  simp [original]
private theorem right_actual (old a) : rightExpr.actual old a = natGerm (rightPart old a) := by
  apply natGerm_eq.mpr
  exact ⟨0,fun k _ => by simp [rightExpr,Formal.actual,actual,evaluate,original,rightPart]⟩
private theorem right_shadow (old a) : rightExpr.shadow old a = natGerm a := by
  apply natGerm_eq.mpr
  exact ⟨0,fun k _ => by simp [rightExpr,Formal.shadow,shadow,original]⟩

/-- The submodel coordinate domain is a subset of Pierce's actual quotient
of admissible N⁰ traces. -/
def Genuine {M : Type} [Add M] [Zero M] (P : Submodel M) : Prop :=
  ∀ t, P.Domain t → ∃ u : DoubleTrace.LevelZero, DoubleTrace.germ u.val = t

theorem finite_substitution {M : Type} [Add M] [Zero M] (P : Submodel M) (count : CountableIndex M)
    (valid : Genuine P) (a : Nat → Nat) (ha : TendsToInfinity a) :
    ∃ R : Substitution P, ∃ u v : DoubleTrace.LevelZero,
      DoubleTrace.germ u.val ≠ 0 ∧ DoubleTrace.germ v.val ≠ 0 ∧
      DoubleTrace.germ u.val + DoubleTrace.germ v.val = natGerm a ∧
      R.supported (DoubleTrace.germ u.val) ∧ R.supported (DoubleTrace.germ v.val) ∧
      R.project (DoubleTrace.germ u.val) = 0 ∧ R.project (DoubleTrace.germ v.val) = natGerm a := by
  classical
  let C := enumerateCoordinates (τ := P.trace.map) (seed := P.value) count (by
    intro e
    obtain ⟨enum,hs⟩ := P.countable e
    exact ⟨fun n => some (enum n).val, fun xs hx => (hs ⟨xs,hx⟩).elim fun n hn =>
      ⟨n,congrArg (fun v : {w // P.value e w} => some v.val) hn⟩⟩)
  let old (i : Nat) : Nat → Nat := if h : ∃ u, natGerm u = C.atom i then h.choose else fun _ => 0
  have rep {t} (ht : P.Domain t) : ∃ x : Formal, x.actual old a = t ∧ x.shadow old a = t := by
    obtain ⟨z,hz⟩ := valid t ht
    rcases decompose_genuine z with h | h | ⟨v,hv,_⟩
    · exact ⟨.full,h.symm.trans hz,h.symm.trans hz⟩
    · exact ⟨zeroExpr,(zero_actual old a).trans (h.symm.trans hz),(zero_shadow old a).trans (h.symm.trans hz)⟩
    · obtain ⟨e,xs,he,ht⟩ := ht
      obtain ⟨i,hi⟩ := C.letter he t ht
      have hh : ∃ v, natGerm v = C.atom i := ⟨v,hv.trans (hz.trans hi.symm)⟩
      have eq : natGerm (old i) = t := by simpa only [old,dif_pos hh] using hh.choose_spec.trans hi
      exact ⟨unitExpr i,(unit_actual _ _ _).trans eq,(unit_shadow _ _ _).trans eq⟩
  let R : Substitution P := {
    supported := Supported old a
    old := fun h => (rep h).elim fun x hx => ⟨x,hx.1⟩
    project := project old a
    fix_old := by
      intro t ht
      obtain ⟨x,hx,hy⟩ := rep ht
      rw [← hx,project_actual old a ha]
      exact hy.trans hx.symm
    zero_supported := ⟨zeroExpr,zero_actual _ _⟩
    add_supported := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨x.plus y, Formal.actual_add _ _ _ _⟩
    map_zero := (congrArg (project old a) (zero_actual old a).symm).trans
      ((project_actual old a ha zeroExpr).trans (zero_shadow _ _))
    map_add := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      rw [← Formal.actual_add,project_actual old a ha, project_actual old a ha,project_actual old a ha]
      exact Formal.shadow_add _ _ _ _
    map_full := project_actual old a ha .full }
  obtain ⟨leftPos,rightPos⟩ := parts_positive old ha
  refine ⟨R,⟨raw (leftPart old a),genuine _ leftPos⟩,⟨raw (rightPart old a),genuine _ rightPos⟩,
    positive leftPos,positive rightPos,?_,⟨leftExpr,left_actual old a⟩,
    ⟨rightExpr,right_actual old a⟩,?_,?_⟩
  · exact (natGerm_add _ _).symm.trans (natGerm_eq.mpr ⟨0,fun k _ => parts_sum old a k⟩)
  · exact (congrArg R.project (left_actual old a).symm).trans ((project_actual old a ha _).trans (left_shadow old a))
  · exact (congrArg R.project (right_actual old a).symm).trans ((project_actual old a ha _).trans (right_shadow old a))

private def AdmissibleCoordinate (t : Germ) : Prop := ∃ u : DoubleTrace.LevelZero, DoubleTrace.germ u.val = t

private theorem admissible_total (xs : Word) (h : ∀ t ∈ xs, AdmissibleCoordinate t) :
    AdmissibleCoordinate (DecompositionProfiles.total xs) := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons t ts ih =>
    obtain ⟨a,ha⟩ := h t (by simp)
    obtain ⟨b,hb⟩ := ih (fun z hz => h z (by simp [hz]))
    exact ⟨a+b,(DoubleTrace.germ_add _ _).trans (by rw [ha,hb]; rfl)⟩

private theorem insert_genuine {M : Type} [Add M] [Zero M] {P : Submodel M} (valid : Genuine P)
    (cnt : CountableIndex M) {e w} (ne tr) (ok : ∀ t ∈ w, AdmissibleCoordinate t) :
    Genuine (P.insertWord cnt e w ne tr) := by
  intro t ht
  obtain ⟨g,xs,h,mem⟩ := ht
  let V : Value M := fun _ words => ∀ t ∈ words, AdmissibleCoordinate t
  have closed : Closed P.trace.map V := {
    single := fun a t ht => valid t ⟨a,_,P.closed.single a,ht⟩
    subadd := by
      rintro _ _ _ ⟨cols,hl,hr,rfl⟩ t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      obtain ⟨a,ha⟩ := hl p.1 (List.mem_map.mpr ⟨p,hp,rfl⟩)
      obtain ⟨b,hb⟩ := hr p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩)
      exact ⟨a+b,(DoubleTrace.germ_add _ _).trans (by rw [ha,hb])⟩
    collect := by
      intro _ _ hx parts _ perm t ht
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      exact admissible_total s (fun z hz => hx z (perm.mem_iff.mp (List.mem_flatten.mpr ⟨s,hs,hz⟩)))
    duplicate := fun ih z hz => ih z (by simpa using hz) }
  have seed {a words} (h : P.insertAt e w a words) : V a words := by
    rcases h with h | ⟨rfl,rfl⟩
    · exact fun z hz => valid z ⟨a,words,h,hz⟩
    · exact ok
  exact least closed seed h t mem

/-- Pierce's separation lemma 2.19.2 in the manuscript's stronger
submodel language. A full trace uses a growing modulus; a trace represented
by a finite-valued sequence uses the diagonal midpoint perturbation.
The resulting submodel still takes admissible values. -/
theorem separate {M : Type} [Add M] [Zero M] [MonoidLaws M] (P : Submodel M)
    (cnt : CountableIndex M) (valid : Genuine P) {e f : M} (hn : ¬ ∃ d, e+d=f) :
    ∃ Q : Submodel M, Q.Expands P ∧ Genuine Q ∧
      ∃ u v : DoubleTrace.LevelZero, DoubleTrace.germ u.val ≠ 0 ∧ DoubleTrace.germ v.val ≠ 0 ∧
      Q.value e [DoubleTrace.germ u.val,DoubleTrace.germ v.val] ∧
      ¬ Q.value f [DoubleTrace.germ u.val,DoubleTrace.germ v.val] := by
  have he : e ≠ 0 := by rintro rfl; exact hn ⟨f,MonoidLaws.zero_add _⟩
  have pos : P.trace.map e ≠ 0 := fun h => he (P.trace.reflectZero e h)
  have domain : P.Domain (P.trace.map e) := ⟨e,_,P.closed.single e,by simp⟩
  obtain ⟨z,hz⟩ := valid _ domain
  have witness : ∃ R : Substitution P, ∃ u v : DoubleTrace.LevelZero,
      DoubleTrace.germ u.val ≠ 0 ∧ DoubleTrace.germ v.val ≠ 0 ∧
      DoubleTrace.germ u.val + DoubleTrace.germ v.val = P.trace.map e ∧
      R.supported (DoubleTrace.germ u.val) ∧ R.supported (DoubleTrace.germ v.val) ∧
      R.project (DoubleTrace.germ u.val) = 0 ∧ R.project (DoubleTrace.germ v.val) = P.trace.map e := by
    rcases decompose_genuine z with h | h | ⟨a,h,ha⟩
    · obtain ⟨R,u,uPos,su,sw,pu⟩ := FullMarker.fresh_substitution P cnt
      have t := h.symm.trans hz
      let full : DoubleTrace.LevelZero := ⟨.full,Or.inr (Or.inl ⟨rfl,0,fun _ _ => rfl⟩)⟩
      exact ⟨R,u,full,uPos,InitialSubmodel.w_ne_zero,(sum_full _).trans t,su,sw,pu,R.map_full.trans t⟩
    · exact False.elim (pos (hz.symm.trans h))
    · rw [← h.trans hz]
      exact finite_substitution P cnt valid a ha
  obtain ⟨R,u,v,hu,hv,hsum,su,sv,pu,pv⟩ := witness
  let word := [DoubleTrace.germ u.val,DoubleTrace.germ v.val]
  have ne : word ≠ [] := by simp [word]
  have tr : DecompositionProfiles.total word = P.trace.map e := by
    simpa only [word,DecompositionProfiles.total,MonoidLaws.add_zero] using hsum
  let Q := P.insertWord cnt e word ne tr
  have old : P.value e [0,P.trace.map e] := by
    have hp := P.closed.collect (P.closed.single e) [[],[P.trace.map e]] (by simp) (by simp)
    simpa only [List.map_cons,List.map_nil,DecompositionProfiles.total,MonoidLaws.add_zero] using hp
  have memb (t : Germ) (ht : t ∈ word) : t = DoubleTrace.germ u.val ∨ t = DoubleTrace.germ v.val := by
    simpa [word] using ht
  refine ⟨Q,R.insert_expands cnt ne tr (fun t ht =>
    (memb t ht).elim (fun h => h ▸ su) (fun h => h ▸ sv))
    (by simpa only [word,List.map_cons,List.map_nil,pu,pv] using old),
    insert_genuine valid cnt ne tr (fun t ht =>
      (memb t ht).elim (fun h => ⟨u,h.symm⟩) (fun h => ⟨v,h.symm⟩)),
    u,v,hu,hv,P.word_inserted cnt e word ne tr,?_⟩
  intro h
  change (P.insertWord cnt e word ne tr).value f word at h
  rw [P.unchanged_away cnt e word ne tr f hn] at h
  have fix := R.fix_old (t := DoubleTrace.germ u.val) ⟨f,word,h,by simp [word]⟩
  exact hu (fix.symm.trans pu)

end FaithfulBorel.RigidKetonen.PierceSubmodels.IndependentSplit

namespace FaithfulBorel.RigidKetonen.PierceSubmodels

open DoubleTrace (Germ)
open DecompositionProfiles (profilePlus)

namespace Submodel

variable {M : Type} [Add M] [Zero M]

theorem Expands.refl (P : Submodel M) : P.Expands P := fun _ _ _ => Iff.rfl

theorem Expands.mono {P Q : Submodel M} (h : Q.Expands P) {e xs} (ok : P.value e xs) : Q.value e xs :=
  (h e xs (fun _ ht => ⟨e,xs,ok,ht⟩)).mpr ok

theorem Expands.domain {P Q : Submodel M} (h : Q.Expands P) {x} (hx : P.Domain x) : Q.Domain x := by
  obtain ⟨e,xs,ok,mem⟩ := hx
  exact ⟨e,xs,h.mono ok,mem⟩

theorem Expands.trans {P Q R : Submodel M} (h : R.Expands Q) (k : Q.Expands P) : R.Expands P :=
  fun e w dom => (h e w (fun a ha => k.domain (dom a ha))).trans (k e w dom)

theorem Expands.trace_eq {P Q : Submodel M} (h : Q.Expands P) (e : M) :
    Q.trace.map e = P.trace.map e :=
  (Q.common (h.mono (P.closed.single e))).symm.trans (MonoidLaws.add_zero _)

private noncomputable def decodePair (k : Nat) : Nat × Nat := by
  classical
  exact if h : ∃ p : Nat × Nat, SpecialSplit.pairCode p.1 p.2=k then h.choose else (0,0)

private theorem decode_code (n m : Nat) : decodePair (SpecialSplit.pairCode n m)=(n,m) := by
  have h : ∃ p : Nat × Nat, SpecialSplit.pairCode p.1 p.2=SpecialSplit.pairCode n m := ⟨(n,m),rfl⟩
  simp only [decodePair,dif_pos h]
  obtain ⟨ha,hb⟩ := SpecialSplit.pairCode_injective h.choose_spec
  exact Prod.ext ha hb

omit [Add M] [Zero M] in
theorem enumerate_pairs (hm : CountableIndex M) : CountableIndex (M×M) := by
  obtain ⟨f,hf⟩ := hm
  refine ⟨fun k => (f (decodePair k).1,f (decodePair k).2),fun p => ?_⟩
  obtain ⟨n,hn⟩ := hf p.1
  obtain ⟨m,hm⟩ := hf p.2
  exact ⟨SpecialSplit.pairCode n m,by simp only [decode_code]; exact Prod.ext hn hm⟩

theorem expands_later (P : Nat → Submodel M) (inc : ∀ n, (P (n+1)).Expands (P n))
    {n k : Nat} (h : n ≤ k) : (P k).Expands (P n) := by
  induction h with
  | refl => exact Expands.refl _
  | step _ ih => exact (inc _).trans ih

/-- On a fixed monoid, the limit takes the union of the permitted words at
    each index. The common trace is already fixed by the first stage. -/
noncomputable def omegaUnion (P : Nat → Submodel M) (inc : ∀ n, (P (n+1)).Expands (P n)) :
    Submodel M where
  trace := (P 0).trace
  value e xs := ∃ n, (P n).value e xs
  closed := {
    single := fun e => ⟨0,(P 0).closed.single e⟩
    subadd := by
      rintro e f w ⟨cols,⟨n,hn⟩,⟨m,hm⟩,rfl⟩
      exact ⟨max n m,(P _).closed.subadd ⟨cols,
        (expands_later P inc (Nat.le_max_left n m)).mono hn,
        (expands_later P inc (Nat.le_max_right n m)).mono hm,rfl⟩⟩
    collect := by
      rintro e w ⟨n,hn⟩ bins hb hp
      exact ⟨n,(P n).closed.collect hn bins hb hp⟩
    duplicate := by
      rintro e w ⟨n,hn⟩
      exact ⟨n,(P n).closed.duplicate hn⟩ }
  common := by
    rintro e w ⟨n,hn⟩
    exact ((P n).common hn).trans ((expands_later P inc (Nat.zero_le n)).trace_eq e)
  nonempty_words := by rintro e w ⟨n,hn⟩; exact (P n).nonempty_words hn
  countable := by
    intro e
    let enum n := ((P n).countable e).choose
    let read (p : Nat× Nat) : {w // ∃ n, (P n).value e w} :=
      ⟨(enum p.1 p.2).val,p.1,(enum p.1 p.2).property⟩
    refine ⟨fun k => read (decodePair k),fun w => ?_⟩
    obtain ⟨n,hn⟩ := w.property
    obtain ⟨j,hj⟩ := ((P n).countable e).choose_spec ⟨w.val,hn⟩
    refine ⟨SpecialSplit.pairCode n j,?_⟩
    simp only [decode_code]
    apply Subtype.ext
    change (enum n j).val=w.val
    exact congrArg (fun z : {xs // (P n).value e xs} => z.val) hj

theorem omegaUnion_expands (P : Nat → Submodel M) (inc : ∀ n, (P (n+1)).Expands (P n)) (n : Nat) :
    (omegaUnion P inc).Expands (P n) := by
  intro e w dom
  constructor
  · rintro ⟨m,hm⟩
    have later := (expands_later P inc (Nat.le_max_left m n)).mono hm
    exact (expands_later P inc (Nat.le_max_right m n) e w dom).mp later
  · exact fun hn => ⟨n,hn⟩

theorem omegaUnion_genuine (P : Nat → Submodel M) (inc : ∀ n, (P (n+1)).Expands (P n))
    (hg : ∀ n, IndependentSplit.Genuine (P n)) : IndependentSplit.Genuine (omegaUnion P inc) := by
  rintro t ⟨e,w,⟨n,hn⟩,ht⟩
  exact hg n t ⟨e,w,hn,ht⟩

end Submodel
end FaithfulBorel.RigidKetonen.PierceSubmodels

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.IndependentSplit

open DoubleTrace

variable {M : Type} [Add M] [Zero M] [MonoidLaws M]

/-- A positive separating pair, with its two coordinates in the genuine
    quotient of N⁰ and its absence certified at the other index. -/
def Marker (P : Submodel M) (e f : M) : Prop :=
  ∃ u v : LevelZero, germ u.val ≠ 0 ∧ germ v.val ≠ 0 ∧
    P.value e [germ u.val,germ v.val] ∧ ¬ P.value f [germ u.val,germ v.val]

omit [MonoidLaws M] in
theorem Marker.persists {P Q : Submodel M} (old : Q.Expands P) {e f : M}
    (h : Marker P e f) : Marker Q e f := by
  obtain ⟨u,v,hu,hv,yes,no⟩ := h
  exact ⟨u,v,hu,hv,old.mono yes,fun bad => no ((old f _ (fun _ ht => ⟨e,_,yes,ht⟩)).mp bad)⟩

private theorem step (P : Submodel M) (cnt : CountableIndex M) (good : Genuine P) (p : M×M) :
    ∃ Q : Submodel M, Q.Expands P ∧ Genuine Q ∧ ((¬ ∃ d, p.1+d=p.2) → Marker Q p.1 p.2) := by
  by_cases h : ∃ d, p.1+d=p.2
  · exact ⟨P,Submodel.Expands.refl _,good,fun bad => False.elim (bad h)⟩
  · obtain ⟨Q,ext,valid,mark⟩ := separate P cnt good h
    exact ⟨Q,ext,valid,fun _ => mark⟩

/-- Separation substage of the modified Basic Lemma. Enumerate every
    ordered pair of the countable monoid; one expansion per stage suffices
    because a marker on the old domain remains a marker at the limit. -/
theorem separate_all (P : Submodel M) (cnt : CountableIndex M) (good : Genuine P) :
    ∃ Q : Submodel M, Q.Expands P ∧ Genuine Q ∧
      ∀ e f, (¬ ∃ d, e+d=f) → Marker Q e f := by
  classical
  obtain ⟨pair,covers⟩ := Submodel.enumerate_pairs cnt
  let State := {A : Submodel M // Genuine A}
  let advance (n : Nat) (A : State) : State :=
    ⟨(step A.val cnt A.property (pair n)).choose,
     (step A.val cnt A.property (pair n)).choose_spec.2.1⟩
  let stages : Nat → State := Nat.rec ⟨P,good⟩ advance
  let seq (n : Nat) := (stages n).val
  have inc (n : Nat) : (seq (n+1)).Expands (seq n) :=
    (step (seq n) cnt (stages n).property (pair n)).choose_spec.1
  have assigned (n) (h : ¬ ∃ d, (pair n).1+d=(pair n).2) : Marker (seq (n+1)) (pair n).1 (pair n).2 :=
    (step (seq n) cnt (stages n).property (pair n)).choose_spec.2.2 h
  let Q := Submodel.omegaUnion seq inc
  refine ⟨Q,Submodel.omegaUnion_expands seq inc 0,
    Submodel.omegaUnion_genuine seq inc (fun n => (stages n).property),?_⟩
  intro e f hn
  obtain ⟨n,hp⟩ := covers (e,f)
  have hn' : ¬ ∃ d, (pair n).1+d=(pair n).2 := by simpa only [hp] using hn
  have mark := (assigned n hn').persists (Submodel.omegaUnion_expands seq inc (n+1))
  simpa only [hp] using mark

private theorem special_SB {e f : M} (special : SpecialSplit.IsSpecial e)
    (ef : ∃ a, e+a=f) (fe : ∃ b, f+b=e) : e=f := by
  obtain ⟨a,rfl⟩ := ef
  obtain ⟨b,h⟩ := fe
  have absorb : e+(a+b)=e := (MonoidLaws.add_assoc _ _ _).symm.trans h
  have hz := (MonoidLaws.conical _ _ (special _ absorb)).1
  rw [hz,MonoidLaws.add_zero]

/-- Separating all nonsummand pairs establishes model separation for all
    special elements, and supplies a positive binary split word at every
    nonzero index. The actual realization of split words is the other
    substage of the Basic Lemma. -/
theorem separating_expansion (P : Submodel M) (cnt : CountableIndex M) (good : Genuine P) :
    ∃ Q : Submodel M, Q.Expands P ∧ Genuine Q ∧ (∀ e f, (¬ ∃ d, e+d=f) → Marker Q e f) ∧
      (∀ e f, SpecialSplit.IsSpecial e → Q.value e=Q.value f → e=f) ∧
      (∀ e : M, e≠0 → ∃ u v : LevelZero, germ u.val≠0 ∧ germ v.val≠0 ∧ Q.value e [germ u.val,germ v.val]) := by
  obtain ⟨Q,ex,hg,m⟩ := separate_all P cnt good
  refine ⟨Q,ex,hg,m,?_,?_⟩
  · intro e f hs eq
    have summand {a b : M} (hVal : Q.value a=Q.value b) : ∃ d, a+d=b := by
      apply Classical.byContradiction; intro hn
      obtain ⟨u,v,_,_,yes,no⟩ := m a b hn
      exact no (hVal ▸ yes)
    exact special_SB hs (summand eq) (summand eq.symm)
  · intro e he
    obtain ⟨u,v,hu,hv,yes,_⟩ := m e 0 (by rintro ⟨d,h⟩; exact he ((MonoidLaws.conical _ _ h).1))
    exact ⟨u,v,hu,hv,yes⟩

end FaithfulBorel.RigidKetonen.PierceSubmodels.IndependentSplit

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.WordRefinement

open DecompositionProfiles (total)
open DoubleTrace (Germ)

private theorem flatten_singles {α : Type} (xs : List α) :
    (xs.map (fun x => [x])).flatten = xs := by
  induction xs <;> simp_all

private theorem total_singles (xs : Word) : (xs.map (fun x => [x])).map total = xs := by
  induction xs <;> simp_all [total,MonoidLaws.add_zero]

def Collect (xs ys : Word) : Prop :=
  ∃ parts : List Word, parts ≠ [] ∧ parts.flatten.Perm xs ∧ parts.map total = ys

theorem collect_perm {xs ys : Word} (ne : xs ≠ []) (p : ys.Perm xs) : Collect xs ys :=
  ⟨ys.map (fun y => [y]), by
    intro hl
    have hz := p.length_eq
    have hy := List.map_eq_nil_iff.mp hl
    subst ys; simp_all,
    by simpa only [flatten_singles] using p,total_singles ys⟩

theorem collect_append {xs ys : Word} (h : Collect xs ys) (tail : Word) :
    Collect (xs ++ tail) (ys ++ tail) := by
  obtain ⟨parts,ne,p,eq⟩ := h
  refine ⟨parts ++ tail.map (fun x => [x]),by simp [ne],?_,?_⟩
  · rw [List.flatten_append,flatten_singles]
    exact p.append_right tail
  · rw [List.map_append,eq,total_singles]

/-- Generalized hats: the least collection- and duplication-closed word
set containing one specified word. The seed may be an entire tail. -/
inductive Rewrites (seed : Word) : Word → Prop
  | start : Rewrites seed seed
  | collect {x y} : Rewrites seed x → Collect x y → Rewrites seed y
  | duplicate {xs} : Rewrites seed (InitialSubmodel.w::xs) →
      Rewrites seed (InitialSubmodel.w::InitialSubmodel.w::xs)

variable {M : Type} [Add M] [Zero M] (P : Submodel M)

theorem collects {e x y} (h : P.value e x) (op : Collect x y) : P.value e y := by
  obtain ⟨parts,ne,p,rfl⟩ := op
  exact P.closed.collect h parts ne p

/-- Rewrites on a prefix preserve the untouched suffix of an old word. -/
theorem rewrite_prefix {e u v tail} (r : Rewrites u v) (h : P.value e (u++tail)) :
    P.value e (v++tail) := by
  induction r with
  | start => exact h
  | collect _ col ih => exact collects P ih (collect_append col tail)
  | duplicate _ ih => exact P.closed.duplicate ih

private theorem swap_at {e} {u v : Word} (h : P.value e (u++v)) : P.value e (v++u) :=
  collects P h (collect_perm (P.nonempty_words h) List.perm_append_comm)

private theorem interleave (cols : List (Germ × Germ)) :
    (cols.map (fun c => [c.1,c.2])).flatten.Perm (cols.map Prod.fst ++ cols.map Prod.snd) := by
  induction cols with
  | nil => exact .nil
  | cons c cols ih =>
    simp only [List.map_cons,List.flatten_cons,List.cons_append,List.nil_append]
    exact List.Perm.cons _ ((List.Perm.cons c.2 ih).trans List.perm_middle.symm)

/-- Separate rewrites of a and the tail b can be placed into any common
columns: their columnwise sum is an old allowed word at e. -/
theorem paired {e a tail} (allowed : P.value e (a::tail)) (cols : List (Germ × Germ))
    (first : Rewrites [a] (cols.map Prod.fst)) (second : Rewrites tail (cols.map Prod.snd)) :
    P.value e (cols.map (fun c => c.1+c.2)) := by
  have h₁ := rewrite_prefix P first (tail := tail) allowed
  have h₂ := swap_at P (rewrite_prefix P second (swap_at P h₁))
  have ne : cols ≠ [] := by rintro rfl; exact P.nonempty_words h₂ rfl
  apply collects P h₂
  refine ⟨cols.map (fun c => [c.1,c.2]),by simpa using ne,interleave cols,?_⟩
  simp only [List.map_map,Function.comp_def,total,MonoidLaws.add_zero]

theorem lift_perm {α β : Type} (f : α → β) {xs : List α} {ys : List β}
    (h : ys.Perm (xs.map f)) : ∃ zs : List α, zs.Perm xs ∧ zs.map f = ys := by
  induction ys generalizing xs with
  | nil =>
    have hl := h.length_eq
    cases xs with
    | nil => exact ⟨[],.nil,rfl⟩
    | cons x xs => simp at hl
  | cons y ys ih =>
    have hy := h.mem_iff.mp (show y ∈ y::ys by simp)
    obtain ⟨x,hx,hxy⟩ := List.mem_map.mp hy
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hx
    have q : (l ++ x :: r).Perm (x :: (l++r)) := List.perm_middle
    have h' : (y::ys).Perm (y:: (l++r).map f) := by
      simpa only [List.map_cons,hxy] using h.trans (q.map f)
    obtain ⟨s,ps,ms⟩ := ih h'.cons_inv
    exact ⟨x::s,(ps.cons x).trans q.symm,by simp [ms,hxy]⟩

private theorem split_map {α β : Type} (f : α → β) (ys tail : List β) (xs : List α)
    (h : xs.map f = ys ++ tail) :
    ∃ l r, l++r=xs ∧ l.map f=ys ∧ r.map f=tail := by
  induction ys generalizing xs with
  | nil => exact ⟨[],xs,rfl,rfl,h⟩
  | cons y ys ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      obtain ⟨hx,ht⟩ := List.cons.inj h
      obtain ⟨l,r,he,hl,hr⟩ := ih xs ht
      exact ⟨x::l,r,by simp [he],by simp [hl,hx],hr⟩

theorem split_blocks {α β : Type} (f : α → β) (parts : List (List β)) (xs : List α)
    (h : xs.map f = parts.flatten) :
    ∃ groups : List (List α), groups.flatten=xs ∧ groups.map (List.map f)=parts := by
  induction parts generalizing xs with
  | nil => exact ⟨[],(List.map_eq_nil_iff.mp h).symm,rfl⟩
  | cons p ps ih =>
    obtain ⟨l,r,e,hl,hr⟩ := split_map f p ps.flatten xs h
    obtain ⟨gs,g₁,g₂⟩ := ih r hr
    exact ⟨l::gs,by simp [g₁,e],by simp [hl,g₂]⟩

private theorem sum_cols (cs : List (Germ × Germ)) :
    total (cs.map (fun c => c.1+c.2)) = total (cs.map Prod.fst) + total (cs.map Prod.snd) := by
  induction cs with
  | nil => exact (MonoidLaws.zero_add _).symm
  | cons c cs ih =>
    simp only [List.map_cons,total,ih]
    rw [MonoidLaws.add_assoc,← MonoidLaws.add_assoc c.2,MonoidLaws.add_comm c.2,
      MonoidLaws.add_assoc,← MonoidLaws.add_assoc c.1]

theorem flatten_map {α β : Type} (f : α → β) (parts : List (List α)) :
    (parts.map (List.map f)).flatten = parts.flatten.map f := by
  induction parts <;> simp_all

/-- Collection of a coordinatewise sum lifts simultaneously to the two
summand rows. Reorder the actual columns and partition them into the
groups that witness collection. -/
theorem lift_collect (cols : List (Germ × Germ)) {out : Word}
    (op : Collect (cols.map (fun c => c.1+c.2)) out) :
    ∃ ys : List (Germ × Germ), Collect (cols.map Prod.fst) (ys.map Prod.fst) ∧
      Collect (cols.map Prod.snd) (ys.map Prod.snd) ∧ ys.map (fun c => c.1+c.2)=out := by
  obtain ⟨parts,ne,p,eq⟩ := op
  let add := fun c : Germ × Germ => c.1+c.2
  obtain ⟨cs,perm,mapped⟩ := lift_perm add p
  obtain ⟨gs,gflat,gm⟩ := split_blocks add parts cs mapped
  have gne : gs ≠ [] := by rintro rfl; exact ne gm.symm
  let row (g : List (Germ × Germ)) := (total (g.map Prod.fst),total (g.map Prod.snd))
  refine ⟨gs.map row, ?_, ?_, ?_⟩
  · refine ⟨gs.map (List.map Prod.fst),by simpa using gne,?_,?_⟩
    · rw [flatten_map,gflat]; exact perm.map _
    · simp [row,List.map_map,Function.comp_def]
  · refine ⟨gs.map (List.map Prod.snd),by simpa using gne,?_,?_⟩
    · rw [flatten_map,gflat]; exact perm.map _
    · simp [row,List.map_map,Function.comp_def]
  · rw [← eq,← gm]
    simp only [List.map_map,Function.comp_def]
    exact List.map_congr_left (fun g _ => (sum_cols g).symm)

theorem insert_zero (xs : Word) : Collect xs (0::xs) := by
  refine ⟨[] :: xs.map (fun a => [a]),by simp,?_,?_⟩
  · simp only [List.flatten_cons,List.nil_append,flatten_singles]; exact .refl _
  · simp only [List.map_cons,total_singles,total]

end FaithfulBorel.RigidKetonen.PierceSubmodels.WordRefinement

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.SplitBalance

open SpecialSplit

private local instance {A : Type} [Add A] [Zero A] [MonoidLaws A] :
    Std.Associative (α := A) (·+·) := ⟨MonoidLaws.add_assoc⟩
private local instance {A : Type} [Add A] [Zero A] [MonoidLaws A] :
    Std.Commutative (α := A) (·+·) := ⟨MonoidLaws.add_comm⟩

variable {M W : Type} [Add M] [Zero M] [MonoidLaws M] [Add W] [Zero W] [MonoidLaws W]

inductive CopiesOf (U : W → Prop) : Nat → W → Prop
  | none : CopiesOf U 0 0
  | one_more {n z u} : CopiesOf U n z → U u → CopiesOf U (n+1) (z+u)

omit [MonoidLaws W] in
theorem CopiesOf.single {U : W → Prop} {x} (h : U x) (zeroLeft : 0+x=x) : CopiesOf U 1 x :=
  zeroLeft ▸ CopiesOf.one_more CopiesOf.none h

theorem CopiesOf.combine {U : W → Prop} {n m x y} (h : CopiesOf U n x) (g : CopiesOf U m y) :
    CopiesOf U (n+m) (x+y) := by
  induction g with
  | none => simpa only [Nat.add_zero,MonoidLaws.add_zero] using h
  | one_more g u ih => exact (MonoidLaws.add_assoc x _ _) ▸ CopiesOf.one_more ih u

/-- At a fixed arity, the generator-word sums form a submonoid of the
product of the new index monoid with the coordinatewise word monoid. -/
inductive Fiber (e : M) (old : M → W → Prop) (U V : W → Prop) : Extension M e → W → Prop
  | oldWord {g w} : old g w → Fiber e old U V (embed e g) w
  | leftWord {w} : U w → Fiber e old U V (first e) w
  | rightWord {w} : V w → Fiber e old U V (second e) w
  | addWord {x y u v} : Fiber e old U V x u → Fiber e old U V y v → Fiber e old U V (x+y) (u+v)

private theorem normalize {e : M} (ne : e ≠ 0) {old : M → W → Prop} {U V : W → Prop}
    (unit : old 0 0) (add : ∀ {a b u v}, old a u → old b v → old (a+b) (u+v))
    {x w} (h : Fiber e old U V x w) :
    ∃ g m n z u v, old g z ∧ CopiesOf U m u ∧ CopiesOf V n v ∧
      x = embed e g + copies (first e) m + copies (second e) n ∧ w = z+u+v := by
  letI := extensionLaws e ne
  induction h with
  | oldWord h =>
    exact ⟨_,0,0,_,0,0,h,.none,.none,by simp [copies,MonoidLaws.add_zero],
      by simp [MonoidLaws.add_zero]⟩
  | leftWord h =>
    exact ⟨0,1,0,0,_,0,unit,CopiesOf.single h (MonoidLaws.zero_add _),.none,
      by simp [copies_one,copies_zero,embed_zero,MonoidLaws.zero_add,MonoidLaws.add_zero],
      by simp [MonoidLaws.zero_add,MonoidLaws.add_zero]⟩
  | rightWord h =>
    exact ⟨0,0,1,0,0,_,unit,.none,CopiesOf.single h (MonoidLaws.zero_add _),
      by simp [copies_one,copies_zero,embed_zero,MonoidLaws.zero_add],
      by simp [MonoidLaws.zero_add]⟩
  | addWord _ _ ih jh =>
    obtain ⟨g,m,n,z,u,v,old₁,left₁,right₁,rfl,rfl⟩ := ih
    obtain ⟨b,p,q,t,r,s,old₂,left₂,right₂,rfl,rfl⟩ := jh
    exact ⟨g+b,m+p,n+q,z+t,u+r,v+s,add old₁ old₂,left₁.combine left₂,right₁.combine right₂,
      by rw [embed_add,copies_add,copies_add]; ac_rfl,by ac_rfl⟩

omit [MonoidLaws M] in
private theorem pair_copies {e : M} {old : M → W → Prop} {U V : W → Prop} (unit : old 0 0)
    (add : ∀ {a b u v}, old a u → old b v → old (a+b) (u+v))
    (pair : ∀ {u v}, U u → V v → old e (u+v)) {n u v}
    (h : CopiesOf U n u) (g : CopiesOf V n v) : old (copies e n) (u+v) := by
  induction h generalizing v with
  | none =>
    cases g
    simpa only [copies,MonoidLaws.zero_add] using unit
  | one_more h hu ih =>
    cases g with
    | @one_more _ r s g hv =>
      have o := add (ih g) (pair hu hv)
      exact (show _ + r + (_ + s) = _ + _ + (r + s) by ac_rfl) ▸ o

/-- Balance of the two new generators in every old-index expression is the
reason why the formal closure does not acquire extra words at old indices. -/
theorem recover {e : M} (ne : e ≠ 0) {old : M → W → Prop} {U V : W → Prop}
    (unit : old 0 0) (add : ∀ {a b u v}, old a u → old b v → old (a+b) (u+v))
    (pair : ∀ {u v}, U u → V v → old e (u+v))
    {b w} (h : Fiber e old U V (embed e b) w) : old b w := by
  obtain ⟨g,m,n,z,u,v,oz,hu,hv,eq,rfl⟩ := normalize ne unit add h
  obtain ⟨rfl,heq⟩ := balanced e eq
  rw [heq,MonoidLaws.add_assoc]
  exact add oz (pair_copies unit add pair hu hv)

end FaithfulBorel.RigidKetonen.PierceSubmodels.SplitBalance

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.SplitWords

open DoubleTrace (Germ LevelZero)
open DecompositionProfiles (total)
open WordRefinement (Collect Rewrites)
open SpecialSplit (Extension embed first second)

def Good (t : Germ) : Prop := ∃ r : LevelZero, DoubleTrace.germ r.val = t

theorem good_add {a b} (h : Good a) (g : Good b) : Good (a+b) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  exact ⟨u+v,rfl⟩

theorem good_total (xs : Word) (h : ∀ t ∈ xs, Good t) : Good (total xs) := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons t ts ih => exact good_add (h t (by simp)) (ih (fun z hz => h z (by simp [hz])))

private theorem full_or_finite {x : Germ} (hx : Good x) :
    x = InitialSubmodel.w ∨ ∃ f, IndependentSplit.natGerm f = x := by
  obtain ⟨u,rfl⟩ := hx
  rcases IndependentSplit.decompose_genuine u with h | h | ⟨v,hv,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨fun _ => 0,(show IndependentSplit.natGerm (fun _ => 0) = 0 from
      Quotient.sound ⟨0,fun _ _ => rfl⟩).trans h.symm⟩
  · exact Or.inr ⟨v,hv⟩

theorem full_prime {a b : Germ} (ha : Good a) (hb : Good b) (h : a+b=InitialSubmodel.w) :
    a=InitialSubmodel.w ∨ b=InitialSubmodel.w := by
  rcases full_or_finite ha with h₁ | ⟨f,rfl⟩
  · exact Or.inl h₁
  rcases full_or_finite hb with h₂ | ⟨g,rfl⟩
  · exact Or.inr h₂
  exact False.elim (IndependentSplit.natGerm_ne_full _ ((IndependentSplit.natGerm_add f g).trans h))

private theorem sum_w (x : Germ) : x+InitialSubmodel.w = InitialSubmodel.w := by
  induction x using Quotient.inductionOn with
  | _ t => exact (DoubleTrace.germ_add _ _).symm.trans (congrArg _ (DoubleTrace.plus_full t))

noncomputable def marker (x : Germ) : Germ := by
  classical
  exact if x = InitialSubmodel.w then InitialSubmodel.w else 0

theorem marker_add {a b : Germ} (ha : Good a) (hb : Good b) :
    marker (a+b) = marker a + marker b := by
  classical
  by_cases h : a+b=InitialSubmodel.w
  · rcases full_prime ha hb h with h₁ | h₂
    · rw [h,h₁]; simp [marker,MonoidLaws.add_comm InitialSubmodel.w,sum_w]
    · rw [h,h₂]; simp [marker,sum_w]
  · have na : a ≠ InitialSubmodel.w := by
      rintro rfl
      exact h ((MonoidLaws.add_comm _ _).trans (sum_w b))
    have nb : b ≠ InitialSubmodel.w := fun eq => h (eq ▸ sum_w a)
    simp [marker,h,na,nb,MonoidLaws.zero_add]

private theorem rewrite_good {u v : Word} (r : Rewrites u v) (h : ∀ t ∈ u, Good t) : ∀ t ∈ v, Good t := by
  induction r with
  | start => exact h
  | collect _ col ih =>
    obtain ⟨parts,_,p,rfl⟩ := col
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact good_total s (fun b hb => ih b (p.mem_iff.mp (List.mem_flatten.mpr ⟨s,hs,hb⟩)))
  | duplicate _ ih => intro t ht; apply ih; simpa using ht

variable {M : Type} [Add M] [Zero M]

/-- Sums of generator words, always combined in a common set of columns.
The two new generators are allowed all rewrites of their assigned seeds. -/
inductive Term (P : Submodel M) (e : M) (a : Germ) (tail : Word) : Extension M e → Word → Prop
  | old {g w} : P.value g w → Term P e a tail (embed e g) w
  | left {w} : Rewrites [a] w → Term P e a tail (first e) w
  | right {w} : Rewrites tail w → Term P e a tail (second e) w
  | add {x y} (cols : List (Germ × Germ)) :
      Term P e a tail x (cols.map Prod.fst) → Term P e a tail y (cols.map Prod.snd) →
      Term P e a tail (x+y) (cols.map (fun c => c.1+c.2))

variable {P : Submodel M} {e : M} {a : Germ} {tail : Word}

theorem Term.collect {b xs ys} (h : Term P e a tail b xs) (op : Collect xs ys) : Term P e a tail b ys := by
  induction h generalizing ys with
  | old h => exact .old (WordRefinement.collects P h op)
  | left h => exact .left (.collect h op)
  | right h => exact .right (.collect h op)
  | add cs _ _ ih jh =>
    obtain ⟨cols,l,r,rfl⟩ := WordRefinement.lift_collect cs op
    exact .add cols (ih l) (jh r)

theorem Term.good (valid : IndependentSplit.Genuine P) (allowed : P.value e (a::tail))
    {b xs} (h : Term P e a tail b xs) : ∀ t ∈ xs, Good t := by
  induction h with
  | old h => exact fun t ht => valid t ⟨_,_,h,ht⟩
  | left h => exact rewrite_good h (fun t ht => valid t ⟨_,_,allowed,
      List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ht))⟩)
  | right h => exact rewrite_good h (fun t ht => valid t ⟨_,_,allowed,by simp [ht]⟩)
  | add cs _ _ ih jh =>
    intro t ht
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
    exact good_add (ih c.1 (List.mem_map.mpr ⟨c,hc,rfl⟩)) (jh c.2 (List.mem_map.mpr ⟨c,hc,rfl⟩))

private noncomputable def copyHead : Word → Word
  | [] => []
  | x::xs => marker x :: x :: xs

private theorem old_copy {b xs} (h : P.value b xs) : P.value b (copyHead xs) := by
  classical
  cases xs with
  | nil => exact h
  | cons t ts =>
    by_cases ht : t=InitialSubmodel.w
    · subst t; simpa [copyHead,marker] using P.closed.duplicate h
    · simpa only [copyHead,marker,if_neg ht] using WordRefinement.collects P h (WordRefinement.insert_zero _)

private theorem rewrites_copy {u xs} (h : Rewrites u xs) : Rewrites u (copyHead xs) := by
  classical
  cases xs with
  | nil => exact h
  | cons t ts =>
    by_cases ht : t=InitialSubmodel.w
    · subst t; simpa [copyHead,marker] using Rewrites.duplicate h
    · simpa only [copyHead,marker,if_neg ht] using Rewrites.collect h (WordRefinement.insert_zero _)

private theorem term_copy (valid : IndependentSplit.Genuine P) (allowed : P.value e (a::tail))
    {b xs} (h : Term P e a tail b xs) : Term P e a tail b (copyHead xs) := by
  induction h with
  | old h => exact .old (old_copy h)
  | left h => exact .left (rewrites_copy h)
  | right h => exact .right (rewrites_copy h)
  | add cs l r ih jh =>
    cases cs with
    | nil => exact .add [] l r
    | cons c cs =>
      have hc := marker_add (l.good valid allowed c.1 (by simp)) (r.good valid allowed c.2 (by simp))
      have res := Term.add ((marker c.1,marker c.2)::c::cs) ih jh
      simpa only [List.map_cons,copyHead,hc] using res

theorem Term.duplicate (valid : IndependentSplit.Genuine P) (allowed : P.value e (a::tail))
    {b xs} (h : Term P e a tail b (InitialSubmodel.w::xs)) :
    Term P e a tail b (InitialSubmodel.w::InitialSubmodel.w::xs) := by
  simpa [copyHead,marker] using term_copy valid allowed h

end FaithfulBorel.RigidKetonen.PierceSubmodels.SplitWords

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.SplitWords

open DoubleTrace (Germ)
open DecompositionProfiles (total)
open WordRefinement (Collect Rewrites)
open SpecialSplit (Extension embed first second copies)

/-- Padded coordinates let the balance proof use an ordinary monoid while
the original Lean model continues to represent words by finite lists. -/
private structure Row where
  get : Nat → Germ

private instance : Add Row := ⟨fun x y => ⟨fun n => x.get n + y.get n⟩⟩
private instance : Zero Row := ⟨⟨fun _ => 0⟩⟩

private theorem row_ext {x y : Row} (h : ∀ n, x.get n = y.get n) : x=y := by
  cases x; cases y; exact congrArg Row.mk (funext h)

private instance : MonoidLaws Row where
  add_assoc a b c := row_ext (fun n => MonoidLaws.add_assoc (a.get n) (b.get n) (c.get n))
  add_comm a b := row_ext (fun n => MonoidLaws.add_comm (a.get n) (b.get n))
  zero_add a := row_ext (fun n => MonoidLaws.zero_add (a.get n))
  add_zero a := row_ext (fun n => MonoidLaws.add_zero (a.get n))
  conical a b h := by
    have eq (n) := MonoidLaws.conical (a.get n) (b.get n) (congrArg (fun x : Row => x.get n) h)
    exact ⟨row_ext (fun n => (eq n).1),row_ext (fun n => (eq n).2)⟩

private def pack (xs : Word) : Row := ⟨fun n => xs[n]?.getD 0⟩
private def unpack (n : Nat) (v : Row) : Word := List.ofFn (fun i : Fin n => v.get i.val)

private theorem unpack_pack (xs : Word) : unpack xs.length (pack xs) = xs := by
  apply List.ext_getElem (by simp [unpack])
  intro k ha hb
  simp only [unpack,List.getElem_ofFn,pack,List.getElem?_eq_getElem hb,Option.getD_some]

private theorem pack_sum (cols : List (Germ × Germ)) :
    pack (cols.map (fun c => c.1+c.2)) = pack (cols.map Prod.fst) + pack (cols.map Prod.snd) := by
  apply row_ext
  intro k
  change ((cols.map _)[k]?).getD 0 = ((cols.map _)[k]?).getD 0 + ((cols.map _)[k]?).getD 0
  simp only [List.getElem?_map]
  cases cols[k]? <;> simp [MonoidLaws.zero_add]

private theorem map_fn {α β : Type} (f : α → β) {n} (g : Fin n → α) :
    (List.ofFn g).map f = List.ofFn (fun i => f (g i)) := by
  apply List.ext_getElem (by simp)
  intro k hk h'
  simp only [List.getElem_map,List.getElem_ofFn]

private def columns (n : Nat) (x y : Row) := List.ofFn (fun i : Fin n => (x.get i.val,y.get i.val))

private theorem col₁ n x y : (columns n x y).map Prod.fst = unpack n x :=
  map_fn _ _
private theorem col₂ n x y : (columns n x y).map Prod.snd = unpack n y :=
  map_fn _ _
private theorem colSum n x y : (columns n x y).map (fun c => c.1+c.2) = unpack n (x+y) :=
  map_fn _ _

variable {M : Type} [Add M] [Zero M] [MonoidLaws M]
variable {P : Submodel M} {e : M} {a : Germ} {tail : Word}

omit [MonoidLaws M] in
private theorem fiber_of_term {x w} (h : Term P e a tail x w) (n : Nat) (len : w.length = n) :
    SplitBalance.Fiber e (fun g r => P.value g (unpack n r))
      (fun r => Rewrites [a] (unpack n r)) (fun r => Rewrites tail (unpack n r)) x (pack w) := by
  induction h with
  | old h => subst n; exact .oldWord (unpack_pack _ ▸ h)
  | left h => subst n; exact .leftWord (unpack_pack _ ▸ h)
  | right h => subst n; exact .rightWord (unpack_pack _ ▸ h)
  | add cs _ _ ih jh =>
    rw [pack_sum]
    exact .addWord (ih (by simpa using len)) (jh (by simpa using len))

private theorem nonempty_rewrite {x y : Word} (ne : x ≠ []) (r : Rewrites x y) : y ≠ [] := by
  induction r with
  | start => exact ne
  | collect h col ih =>
    obtain ⟨parts,hne,_,rfl⟩ := col
    simpa using hne
  | duplicate h ih => simp

omit [MonoidLaws M] in
private theorem nonempty_term {x w} (h : Term P e a tail x w) (tailNE : tail ≠ []) : w ≠ [] := by
  induction h with
  | old h => exact P.nonempty_words h
  | left h => exact nonempty_rewrite (by simp) h
  | right h => exact nonempty_rewrite tailNE h
  | add cs _ _ ih _ =>
    intro eq
    exact ih (by simp [List.map_eq_nil_iff.mp eq])

/-- Terms whose signed index is old produce only old words, because the
first and second generators must occur equally often. -/
theorem Term.recover (en : e ≠ 0) (tailNE : tail ≠ []) (allowed : P.value e (a::tail)) {b w}
    (h : Term P e a tail (embed e b) w) : P.value b w := by
  let n := w.length
  have nz : n ≠ 0 := by
    intro hn
    exact nonempty_term h tailNE (List.length_eq_zero_iff.mp hn)
  have unit : P.value 0 (unpack n 0) := by
    have ne : unpack n 0 ≠ [] := by intro eq; apply nz; simpa [unpack] using congrArg List.length eq
    have zeros : ∀ z ∈ unpack n 0, z = 0 := by
      intro z hz
      obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp hz
      exact eq.symm.trans (List.getElem_ofFn hk)
    have z := (zero_iff P.trace P.nonempty_words P.common (unpack n 0)).mpr ⟨ne,zeros⟩
    exact least P.closed id z
  have sum {g b : M} {x y : Row} (hx : P.value g (unpack n x)) (hy : P.value b (unpack n y)) :
      P.value (g+b) (unpack n (x+y)) := P.closed.subadd
        ⟨columns n x y,(col₁ n x y).symm ▸ hx,(col₂ n x y).symm ▸ hy,colSum n x y⟩
  have compat {x y : Row} (hx : Rewrites [a] (unpack n x)) (hy : Rewrites tail (unpack n y)) :
      P.value e (unpack n (x+y)) := by
    have q := WordRefinement.paired P allowed (columns n x y) ((col₁ n x y).symm ▸ hx) ((col₂ n x y).symm ▸ hy)
    exact colSum n x y ▸ q
  have r := SplitBalance.recover en unit (@sum) (@compat) (fiber_of_term h n rfl)
  simpa only [n,unpack_pack] using r

/-- The seed assignments at the old elements and the two new generators.
Closure supplies all allowed word operations, including duplication. -/
def splitSeed (P : Submodel M) (e : M) (a : Germ) (tail : Word) : Value (Extension M e) :=
  fun x w => (∃ b, embed e b = x ∧ P.value b w) ∨
    (x = first e ∧ w = [a]) ∨ (x = second e ∧ w = tail)

omit [MonoidLaws M] in
private theorem seed_term {x w} (h : splitSeed P e a tail x w) : Term P e a tail x w := by
  rcases h with ⟨b,rfl,h⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .old h
  · exact .left .start
  · exact .right .start

private theorem to_single (xs : Word) : Collect xs [total xs] :=
  ⟨[xs],by simp,by simp, rfl⟩

private theorem all_singletons (τ : SpecialSplit.Morphism (Extension M e) Germ)
    (te : ∀ b, τ.map (embed e b) = P.trace.map b)
    (tL : τ.map (first e)=a) (tR : τ.map (second e)=total tail) (x : Extension M e) :
    Term P e a tail x [τ.map x] := by
  let T : Extension M e → Prop := fun x => Term P e a tail x [τ.map x]
  have L : T (first e) := by change Term _ _ _ _ _ [_]; rw [tL]; exact .left .start
  have R : T (second e) := by
    change Term _ _ _ _ _ [_]; rw [tR]; exact .right (.collect .start (to_single tail))
  have orig (b : M) : T (embed e b) := by
    change Term _ _ _ _ _ [_]; rw [te]; exact .old (P.closed.single b)
  have combine {u v} (hu : T u) (hv : T v) : T (u+v) := by
    change Term _ _ _ _ _ [_]
    rw [τ.add]
    exact .add [(τ.map u,τ.map v)] hu hv
  have many {u} (h : T u) (n : Nat) : T (copies u n) := by
    induction n with
    | zero => exact orig 0
    | succ n ih => exact combine ih h
  change T x
  rw [SpecialSplit.generated e x]
  exact combine (combine (orig _) (many L _)) (many R _)

private theorem closure_is_term (valid : IndependentSplit.Genuine P) (allowed : P.value e (a::tail))
    (τ : SpecialSplit.Morphism (Extension M e) Germ)
    (te : ∀ b, τ.map (embed e b) = P.trace.map b)
    (tL : τ.map (first e)=a) (tR : τ.map (second e)=total tail) {x w}
    (h : Generated τ.map (splitSeed P e a tail) x w) : Term P e a tail x w := by
  apply least (τ := τ.map) (seed := splitSeed P e a tail) (V := Term P e a tail) _ seed_term h
  exact {
    single := all_singletons τ te tL tR
    subadd := fun ⟨cols,hl,hr,he⟩ => he ▸ Term.add cols hl hr
    collect := fun hx parts ne perm => hx.collect ⟨parts,ne,perm,rfl⟩
    duplicate := fun h => h.duplicate valid allowed }

/-- A one-step, pure countable submodel extension, retaining exactly the
old word sets at old indices. The entire tail remains available at the
second summand for the next split. -/
structure SplitExtension (U : CountableMonoid) (P : Submodel U.Carrier) (e : U.Carrier)
    (a : Germ) (tail : Word) where
  space : CountableMonoid
  incl : PureEmbedding U.Carrier space.Carrier
  model : Submodel space.Carrier
  genuine : IndependentSplit.Genuine model
  generated : SpecialGenerated U.Carrier → SpecialGenerated space.Carrier
  agree : ∀ b, model.value (incl.toFun b) = P.value b
  trace_old : ∀ b, model.trace.map (incl.toFun b) = P.trace.map b
  left : space.Carrier
  right : space.Carrier
  split : incl.toFun e = left+right
  left_word : model.value left [a]
  right_word : model.value right tail
  left_special : SpecialSplit.IsSpecial left
  right_special : SpecialSplit.IsSpecial right

/-- The manuscript's positive-coordinate version of Pierce 2.18.1(a).
The model here is a submodel: expansion to a model requires the Basic Lemma. -/
noncomputable def split_one (U : CountableMonoid) (P : Submodel U.Carrier) (valid : IndependentSplit.Genuine P)
    (e : U.Carrier) (a : Germ) (tail : Word) (allowed : P.value e (a::tail))
    (ha : a ≠ 0) (ht : total tail ≠ 0) : SplitExtension U P e a tail := by
  classical
  have te : P.trace.map e = a + total tail := (P.common allowed).symm
  have en : e ≠ 0 := by
    rintro rfl
    exact ha ((MonoidLaws.conical _ _ (te.symm.trans P.trace.zero)).1)
  have tailNE : tail ≠ [] := by rintro rfl; exact ht rfl
  let V := splitSpace U e en
  let i : PureEmbedding U.Carrier V.Carrier := splitInclusion e
  let τ := SpecialSplit.lift e P.trace a (total tail) ha ht te
  have tOld (b : U.Carrier) : τ.map (embed e b) = P.trace.map b := SpecialSplit.lift_embed _ _ _ _ _ _ _ _
  have tL : τ.map (first e) = a := SpecialSplit.lift_first _ _ _ _ _ _ _
  have tR : τ.map (second e) = total tail := SpecialSplit.lift_second _ _ _ _ _ _ _
  let seed := splitSeed P e a tail
  have enums (x : V.Carrier) : ∃ enum : Nat → Option Word, ∀ w, seed x w → ∃ n, enum n = some w := by
    obtain ⟨enum,surj⟩ := P.countable x.old
    let decode : Nat → Option Word
      | 0 => some [a]
      | 1 => some tail
      | n+2 => some (enum n).val
    refine ⟨decode, ?_⟩
    intro w hw
    rcases hw with ⟨b,hex,hb⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · have hOld : b = x.old := congrArg Extension.old hex
      obtain ⟨n,hn⟩ := surj ⟨w,hOld ▸ hb⟩
      exact ⟨n+2,congrArg (fun v : {w // P.value x.old w} => some v.val) hn⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  have seedCommon {x w} (hw : seed x w) : total w = τ.map x := by
    rcases hw with ⟨b,rfl,hb⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (P.common hb).trans (tOld _).symm
    · exact (MonoidLaws.add_zero _).trans tL.symm
    · exact tR.symm
  have seedNonempty {x w} (hw : seed x w) : w ≠ [] := by
    rcases hw with ⟨_,_,hb⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact P.nonempty_words hb
    · simp
    · exact tailNE
  let Q : Submodel V.Carrier := fromSeeds τ seed V.countable enums seedCommon seedNonempty
  have term {x w} (h : Q.value x w) : Term P e a tail x w :=
    closure_is_term valid allowed τ tOld tL tR h
  exact {
    space := V
    incl := i
    model := Q
    genuine := by
      intro t d
      obtain ⟨g,w,hg,hw⟩ := d
      exact (term hg).good valid allowed t hw
    generated := split_generated U e en
    agree := by
      intro b
      funext w
      apply propext
      exact ⟨fun h => (term h).recover en tailNE allowed,
        fun h => Generated.given (Or.inl ⟨b,rfl,h⟩)⟩
    trace_old := tOld
    left := first e
    right := second e
    split := SpecialSplit.split_element e
    left_word := Generated.given (Or.inr (Or.inl ⟨rfl,rfl⟩))
    right_word := Generated.given (Or.inr (Or.inr ⟨rfl,rfl⟩))
    left_special := SpecialSplit.first_special e
    right_special := SpecialSplit.second_special e }

end FaithfulBorel.RigidKetonen.PierceSubmodels.SplitWords

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.SplitWords

open DoubleTrace (Germ)
open DecompositionProfiles (total)

/-- A literal solution of one permitted-tuple request at a submodel stage. -/
structure TupleExtension (U : CountableMonoid) (P : Submodel U.Carrier) (e : U.Carrier) (word : Word) where
  space : CountableMonoid
  incl : PureEmbedding U.Carrier space.Carrier
  model : Submodel space.Carrier
  genuine : IndependentSplit.Genuine model
  generated : SpecialGenerated U.Carrier → SpecialGenerated space.Carrier
  agree : ∀ b, model.value (incl.toFun b) = P.value b
  trace_old : ∀ b, model.trace.map (incl.toFun b) = P.trace.map b
  pieces : List space.Carrier
  sum : total pieces = incl.toFun e
  traces : pieces.map model.trace.map = word

private theorem remove_zero {U : CountableMonoid} (P : Submodel U.Carrier) {e t ts}
    (h : P.value e (0::t::ts)) : P.value e (t::ts) := by
  have op : WordRefinement.Collect [0,t] [t] :=
    ⟨[[0,t]],by simp,by simp,by simp [total,MonoidLaws.zero_add,MonoidLaws.add_zero]⟩
  exact WordRefinement.collects P h (WordRefinement.collect_append op ts)

private theorem all_zero (ts : Word) (h : total ts = 0) : ts = List.replicate ts.length 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨ht,hrest⟩ := MonoidLaws.conical _ _ h
    rw [List.length_cons,List.replicate_succ]
    exact (congrArg (·::ts) ht).trans (congrArg (0::·) (ih hrest))

private theorem zero_sum {U : CountableMonoid} (n : Nat) : total (List.replicate n (0 : U.Carrier)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,total,ih,MonoidLaws.zero_add]

/-- Iterating the pure, old-value-preserving split realizes a finite tuple
of arbitrary length. Zeros may occur anywhere and the all-zero tuple is
realized inside the original monoid. -/
theorem split_finite (U : CountableMonoid) (P : Submodel U.Carrier) (valid : IndependentSplit.Genuine P)
    (e : U.Carrier) (word : Word) (allowed : P.value e word) : Nonempty (TupleExtension U P e word) := by
  induction word generalizing U with
  | nil => exact False.elim (P.nonempty_words allowed rfl)
  | cons a tail ih =>
    by_cases z : total tail = 0
    · have he : a = P.trace.map e := by
        have h := P.common allowed
        change a + total tail = _ at h
        rwa [z,MonoidLaws.add_zero] at h
      refine ⟨{space := U, incl := PureEmbedding.id _, model := P, genuine := valid, generated := id,
               agree := fun _ => rfl, trace_old := fun _ => rfl,
               pieces := e :: List.replicate tail.length 0, sum := ?_, traces := ?_}⟩
      · exact (congrArg (e+·) (zero_sum (U := U) tail.length)).trans (MonoidLaws.add_zero _)
      · simp only [List.map_cons,List.map_replicate,P.trace.zero]
        exact (congrArg (·::List.replicate tail.length 0) he.symm).trans
          (congrArg (a::·) (all_zero tail z).symm)
    by_cases ha : a = 0
    · subst a
      have ht : P.value e tail := by
        cases tail with
        | nil => exact False.elim (z rfl)
        | cons t ts => exact remove_zero P allowed
      obtain ⟨E⟩ := ih U P valid e ht
      refine ⟨{E with pieces := 0::E.pieces, sum := ?_, traces := ?_}⟩
      · exact (MonoidLaws.zero_add _).trans E.sum
      · simp only [List.map_cons,E.model.trace.zero,E.traces]
    · let B := split_one U P valid e a tail allowed ha z
      obtain ⟨E⟩ := ih B.space B.model B.genuine B.right B.right_word
      have leftTrace : B.model.trace.map B.left = a :=
        (B.model.common B.left_word).symm.trans (MonoidLaws.add_zero _)
      refine ⟨{space := E.space, incl := E.incl.comp B.incl, model := E.model,
               genuine := E.genuine, generated := fun h => E.generated (B.generated h),
               agree := fun b => (E.agree _).trans (B.agree b),
               trace_old := fun b => (E.trace_old _).trans (B.trace_old b),
               pieces := E.incl.toFun B.left :: E.pieces, sum := ?_, traces := ?_}⟩
      · change E.incl.toFun B.left + total E.pieces = E.incl.toFun (B.incl.toFun e)
        rw [E.sum,B.split,E.incl.map_add]
      · simp only [List.map_cons,E.trace_old,leftTrace,E.traces]

end FaithfulBorel.RigidKetonen.PierceSubmodels.SplitWords

namespace FaithfulBorel.RigidKetonen.PierceSubmodels
open DecompositionProfiles PiercePartitions

private theorem flat_empty (n : Nat) : (List.replicate n ([] : Word)).flatten = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

private theorem map_zeroes (w : Word) :
    w.map (fun _ => (0 : DoubleTrace.Germ)) = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.replicate_succ,ih]

/-- Every actual nonempty finite decomposition gives a permitted word, by
padding singletons with zeros and applying subadditivity. -/
theorem Submodel.true_word {U : CountableMonoid} (P : Submodel U.Carrier) (xs : List U.Carrier)
    (ne : xs ≠ []) : P.value (total xs) (xs.map P.trace.map) := by
  induction xs with
  | nil => exact False.elim (ne rfl)
  | cons a as ih =>
    cases as with
    | nil => simpa only [List.map_cons,List.map_nil,total,MonoidLaws.add_zero] using P.closed.single a
    | cons b bs =>
      let w := (b::bs).map P.trace.map
      have old := ih (by simp)
      have padded := P.closed.collect (P.closed.single a)
        ([P.trace.map a] :: List.replicate w.length []) (by simp) (by simp [flat_empty])
      have right := WordRefinement.collects P old (WordRefinement.insert_zero w)
      let cols := (P.trace.map a,0) :: w.map (fun t => (0,t))
      refine P.closed.subadd ⟨cols,?_,?_,?_⟩
      · simpa [cols,List.map_map,Function.comp_def,total,MonoidLaws.add_zero,map_zeroes] using padded
      · simpa [cols,List.map_map,Function.comp_def] using right
      · simp [cols,w,List.map_map,Function.comp_def,MonoidLaws.add_zero,MonoidLaws.zero_add]

/-- A concrete terminal model over the special extension. Its values are
Pierce's countable families of words, and every permitted word is realized
by actual summands in the indicated refinement monoid. -/
structure Saturated (S : CountableMonoid) where
  space : CountableMonoid
  base : PureEmbedding S.Carrier space.Carrier
  model : Submodel space.Carrier
  gen : SpecialGenerated space.Carrier
  matrix : BinaryRefinement space.Carrier
  separates : ∀ e f, SpecialSplit.IsSpecial e → model.value e = model.value f → e=f
  realizes : ∀ e w, model.value e w → ∃ xs, total xs=e ∧ xs.map model.trace.map=w
  genuine : IndependentSplit.Genuine model
  origin : ∀ e : S.Carrier, e ≠ 0 → model.trace.map (base.toFun e) = DoubleTrace.germ .full

namespace Saturated
variable {S : CountableMonoid} (T : Saturated S)

theorem value_eq (a : T.space.Carrier) :
    T.model.value a = decompositionProfile T.model.trace.map a := by
  funext w
  apply propext
  constructor
  · intro h
    obtain ⟨xs,s,eq⟩ := T.realizes a w h
    exact ⟨xs,fun n => T.model.nonempty_words h (by simpa [n] using eq.symm),s,eq⟩
  · rintro ⟨xs,ne,s,rfl⟩
    exact s ▸ T.model.true_word xs ne

def raw (e : T.space.Carrier) : MeasureValue where
  words := T.model.value e
  germ := T.model.trace.map e
  singleton_iff := fun a => ⟨fun h => (MonoidLaws.add_zero a).symm.trans (T.model.common h),
    fun h => h.symm ▸ T.model.closed.single e⟩

theorem raw_add (a b : T.space.Carrier) : T.raw (a+b)=T.raw a+T.raw b := by
  apply MeasureValue.ext
  change T.model.value (a+b) = profilePlus (T.model.value a) (T.model.value b)
  rw [T.value_eq,T.value_eq,T.value_eq]
  exact profile_add T.model.trace.map T.model.trace.add T.matrix a b

def Values := {w : MeasureValue // ∃ a, T.raw a = w}
def label (a : T.space.Carrier) : T.Values := ⟨T.raw a,a,rfl⟩
instance : Zero T.Values := ⟨T.label 0⟩
instance : Add T.Values where
  add v w := ⟨v.val+w.val,by
    obtain ⟨a,ha⟩ := v.property
    obtain ⟨b,hb⟩ := w.property
    exact ⟨a+b,by rw [T.raw_add,ha,hb]⟩⟩

theorem label_add (a b : T.space.Carrier) : T.label (a+b)=T.label a+T.label b :=
  Subtype.ext (T.raw_add a b)

theorem label_surj (w : T.Values) : ∃ a, T.label a=w := by
  obtain ⟨a,ha⟩ := w.property
  exact ⟨a,Subtype.ext ha⟩

def profile : ProfileModel T.space.Carrier T.Values where
  label := T.label
  add := T.label_add
  generated := T.gen
  separates := fun x y sp h => T.separates x y sp (congrArg (fun z : T.Values => z.val.words) h)
  refinement := T.matrix

instance : MonoidLaws T.Values where
  add_assoc := by
    intro u v w
    obtain ⟨a,rfl⟩ := T.label_surj u
    obtain ⟨b,rfl⟩ := T.label_surj v
    obtain ⟨c,rfl⟩ := T.label_surj w
    simp only [← T.label_add,MonoidLaws.add_assoc]
  add_comm := by
    intro u v
    obtain ⟨a,rfl⟩ := T.label_surj u
    obtain ⟨b,rfl⟩ := T.label_surj v
    rw [← T.label_add,MonoidLaws.add_comm a b,T.label_add]
  zero_add := by
    intro w
    obtain ⟨a,rfl⟩ := T.label_surj w
    exact (T.label_add 0 a).symm.trans (congrArg T.label (MonoidLaws.zero_add _))
  add_zero := by
    intro w
    obtain ⟨a,rfl⟩ := T.label_surj w
    exact (T.label_add a 0).symm.trans (congrArg T.label (MonoidLaws.add_zero _))
  conical := by
    intro u v eq
    obtain ⟨a,rfl⟩ := T.label_surj u
    obtain ⟨b,rfl⟩ := T.label_surj v
    have zeroSp : SpecialSplit.IsSpecial (0 : T.space.Carrier) := by
      intro x h; simpa only [MonoidLaws.zero_add] using h
    have same : (0 : T.space.Carrier) = a+b :=
      T.profile.separates 0 (a+b) zeroSp ((T.label_add a b).trans eq).symm
    obtain ⟨rfl,rfl⟩ := MonoidLaws.conical _ _ same.symm
    exact ⟨rfl,rfl⟩

def labels : LabelSystem T.space T.Values where
  model := T.profile
  totalLabel w := w.val.germ
  totalLabel_zero := T.model.trace.zero
  totalLabel_add _ _ := rfl
  model_zero := rfl

end Saturated
end FaithfulBorel.RigidKetonen.PierceSubmodels
end

/-! ## Source module PierceC -/
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace FaithfulBorel.RigidKetonen

/-- The outstanding existence inputs for the nontrivial case. The labels of
the terminal model are computed from its realized decomposition profiles. -/
def PierceInputs : Prop :=
  ∀ S : CountableMonoid, SpecialGenerated S.Carrier → (∃ x : S.Carrier, x ≠ 0) →
    ∃ A : ModelStages S, ∃ F : A.ExpansionFacts, ∃ H : A.ValueLaws,
      ∀ Q : (A.toConstruction F).Chain, Nonempty
        (PierceStone.BlockRealization (A.pierceLabels Q H).Upper (A.pierceLabels Q H).trace)

/-- Apply Pierce's partition and Stone-space arguments to the rigid theorem.
The remaining construction hypotheses are exposed in `PierceInputs`. -/
theorem rigidKetonen_of_pierceInputs (h : PierceInputs) : Statement := by
  intro M _ _ _ countable
  classical
  by_cases nonempty : ∃ x : M, x ≠ 0
  · obtain ⟨m, hm⟩ := nonempty
    obtain ⟨S, ⟨i⟩, hs⟩ := exists_special_extension countable
    obtain ⟨A, F, H, geo⟩ := h S hs ⟨i.toFun m, i.map_ne_zero hm⟩
    obtain ⟨Q⟩ := (A.toConstruction F).chain_exists
    obtain ⟨G⟩ := geo Q
    let P := (PierceData.ofRankedBlocks (A.rankedFromProfiles Q H G.rankedBlocks)).restrict i
    exact ⟨P.family, rigidKetonen_of_pierceData P⟩
  · exact rigidKetonen_trivial (fun x => Classical.byContradiction (fun hx => nonempty ⟨x, hx⟩))

/-- The conditional theorem in the form consumed by the graph reduction. -/
theorem reductionInterface_of_pierceInputs (h : PierceInputs) : KetonenInterface.RigidKetonen :=
  toInterface (rigidKetonen_of_pierceInputs h)

/-- The direct form takes one saturated pure extension and charts for its
canonical compatible-pair labels. -/
def SaturatedPierceInputs : Prop :=
  ∀ S : CountableMonoid, SpecialGenerated S.Carrier → (∃ x : S.Carrier, x ≠ 0) →
    ∃ T : PierceSubmodels.Saturated S, Nonempty (PierceStone.BlockRealization T.labels.Upper T.labels.trace)

theorem rigidKetonen_of_saturated (h : SaturatedPierceInputs) : Statement := by
  intro M _ _ _ countable
  classical
  by_cases pos : ∃ a : M, a ≠ 0
  · obtain ⟨a,ha⟩ := pos
    obtain ⟨S,⟨i⟩,sp⟩ := exists_special_extension countable
    obtain ⟨T,⟨G⟩⟩ := h S sp ⟨i.toFun a,i.map_ne_zero ha⟩
    let P := (PierceData.ofRankedBlocks (T.labels.ranked T.base T.origin G.rankedBlocks)).restrict i
    exact ⟨P.family,rigidKetonen_of_pierceData P⟩
  · exact rigidKetonen_trivial (fun a => Classical.byContradiction (fun ha => pos ⟨a,ha⟩))

theorem reductionInterface_of_saturated (h : SaturatedPierceInputs) : KetonenInterface.RigidKetonen :=
  toInterface (rigidKetonen_of_saturated h)

end FaithfulBorel.RigidKetonen

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.StageUnion

open DoubleTrace (Germ)
open IndependentSplit (Genuine)
open DecompositionProfiles (total)

/-- Stages with separation at their special elements. The index monoids
can differ across successive stages. -/
structure Stage where
  space : CountableMonoid
  model : Submodel space.Carrier
  good : Genuine model
  special : SpecialGenerated space.Carrier
  separates : ∀ a b, SpecialSplit.IsSpecial a → model.value a = model.value b → a=b

structure Map (A B : Stage) where
  incl : PureEmbedding A.space.Carrier B.space.Carrier
  expand : Submodel.ExpandsAlong incl A.model B.model

namespace Map
variable {A B D : Stage}

def id (A : Stage) : Map A A := ⟨PureEmbedding.id _,fun _ _ _ => Iff.rfl⟩

theorem word (f : Map A B) {a w} (h : A.model.value a w) : B.model.value (f.incl.toFun a) w :=
  (f.expand a w (fun _ ht => ⟨a,w,h,ht⟩)).mpr h

theorem domain (f : Map A B) {t} (h : A.model.Domain t) : B.model.Domain t := by
  obtain ⟨a,w,h,ht⟩ := h
  exact ⟨_,w,f.word h,ht⟩

theorem trace (f : Map A B) (a) : B.model.trace.map (f.incl.toFun a) = A.model.trace.map a :=
  (B.model.common (f.word (A.model.closed.single a))).symm.trans (MonoidLaws.add_zero _)

def comp (g : Map B D) (f : Map A B) : Map A D where
  incl := g.incl.comp f.incl
  expand a w dom := (g.expand _ w (fun t ht => f.domain (dom t ht))).trans (f.expand a w dom)

end Map

structure Chain where
  stage : Nat → Stage
  step : ∀ n, Map (stage n) (stage (n+1))

namespace Chain
variable (C : Chain)

def tower : Tower where
  stage n := (C.stage n).space
  step n := (C.step n).incl

noncomputable abbrev limit := C.tower.directLimit

private theorem connecting {n k : Nat} (h : n ≤ k) :
    ∃ f : Map (C.stage n) (C.stage k), ∀ a,
      (C.limit.incl k).toFun (f.incl.toFun a) = (C.limit.incl n).toFun a := by
  induction h with
  | refl => exact ⟨Map.id _,fun _ => rfl⟩
  | @step j _ ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨(C.step j).comp f,fun a => (C.limit.commute j (f.incl.toFun a)).trans (hf a)⟩

noncomputable def between {n k : Nat} (h : n ≤ k) := (C.connecting h).choose

theorem coherent {n k : Nat} (h : n ≤ k) (a) :
    (C.limit.incl k).toFun ((C.between h).incl.toFun a) = (C.limit.incl n).toFun a :=
  (C.connecting h).choose_spec a

def At (x : C.limit.space.Carrier) (w : Word) : Prop :=
  ∃ n, ∃ a : (C.stage n).space.Carrier, (C.limit.incl n).toFun a = x ∧ (C.stage n).model.value a w

private theorem traceAgree {n k} (a : (C.stage n).space.Carrier) (b : (C.stage k).space.Carrier)
    (h : (C.limit.incl n).toFun a = (C.limit.incl k).toFun b) :
    (C.stage n).model.trace.map a = (C.stage k).model.trace.map b := by
  let f := C.between (Nat.le_max_left n k)
  let g := C.between (Nat.le_max_right n k)
  have same : f.incl.toFun a = g.incl.toFun b := (C.limit.incl _).injective
    ((C.coherent (Nat.le_max_left n k) a).trans (h.trans (C.coherent (Nat.le_max_right n k) b).symm))
  exact (f.trace a).symm.trans ((congrArg (C.stage _).model.trace.map same).trans (g.trace b))

private theorem traceExists (x : C.limit.space.Carrier) :
    ∃ t, ∃ n, ∃ a : (C.stage n).space.Carrier, (C.limit.incl n).toFun a=x ∧ (C.stage n).model.trace.map a=t := by
  obtain ⟨n,a,h⟩ := C.limit.exhaustive x
  exact ⟨_,n,a,h,rfl⟩

noncomputable def trace (x : C.limit.space.Carrier) := (C.traceExists x).choose

theorem trace_incl (n : Nat) (a : (C.stage n).space.Carrier) :
    C.trace ((C.limit.incl n).toFun a) = (C.stage n).model.trace.map a := by
  obtain ⟨k,b,hb,ht⟩ := (C.traceExists _).choose_spec
  exact ht.symm.trans (C.traceAgree b a hb)

private theorem commonStage (x y : C.limit.space.Carrier) :
    ∃ n, ∃ a b : (C.stage n).space.Carrier, (C.limit.incl n).toFun a = x ∧ (C.limit.incl n).toFun b = y := by
  obtain ⟨n,hn⟩ := C.limit.represented_late x
  obtain ⟨m,hm⟩ := C.limit.represented_late y
  obtain ⟨a,ha⟩ := hn _ (Nat.le_max_left n m)
  obtain ⟨b,hb⟩ := hm _ (Nat.le_max_right n m)
  exact ⟨_,a,b,ha,hb⟩

noncomputable def morphism : SpecialSplit.Morphism C.limit.space.Carrier Germ where
  map := C.trace
  zero := by erw [← (C.limit.incl 0).map_zero,C.trace_incl,(C.stage 0).model.trace.zero]
  add x y := by
    obtain ⟨n,a,b,rfl,rfl⟩ := C.commonStage x y
    erw [← (C.limit.incl n).map_add,C.trace_incl,C.trace_incl,C.trace_incl,(C.stage n).model.trace.add]
  reflectZero x hx := by
    obtain ⟨n,a,rfl⟩ := C.limit.exhaustive x
    erw [C.trace_incl] at hx
    exact ((C.stage n).model.trace.reflectZero a hx) ▸ (C.limit.incl n).map_zero

theorem singleton_at (x : C.limit.space.Carrier) : C.At x [C.trace x] := by
  obtain ⟨n,a,rfl⟩ := C.limit.exhaustive x
  erw [C.trace_incl]
  exact ⟨n,a,rfl,(C.stage n).model.closed.single a⟩

private noncomputable def readWords (n i j : Nat) : Word :=
  let a := (C.stage n).space.countable.choose i
  (((C.stage n).model.countable a).choose j).val

private theorem countable_at (x : C.limit.space.Carrier) : CountableIndex {w // C.At x w} := by
  classical
  let natEnum : CountableIndex Nat := ⟨id,fun n => ⟨n,rfl⟩⟩
  obtain ⟨pair,hp⟩ := Submodel.enumerate_pairs natEnum
  let read (n : Nat) : Word := C.readWords (pair n).1 (pair (pair n).2).1 (pair (pair n).2).2
  let decode (n : Nat) : {w // C.At x w} := if h : C.At x (read n) then ⟨read n,h⟩ else ⟨_,C.singleton_at x⟩
  refine ⟨decode,fun w => ?_⟩
  obtain ⟨n,a,_,h⟩ := w.property
  obtain ⟨i,hi⟩ := (C.stage n).space.countable.choose_spec a
  subst a
  obtain ⟨j,hj⟩ := ((C.stage n).model.countable _).choose_spec ⟨w.val,h⟩
  obtain ⟨k,hk⟩ := hp (i,j)
  obtain ⟨m,hm⟩ := hp (n,k)
  have eq : read m = w.val := by
    rw [show read m = C.readWords n i j by simp [read,hm,hk]]
    unfold readWords
    exact congrArg Subtype.val hj
  have good : C.At x (read m) := eq ▸ w.property
  exact ⟨m,Subtype.ext (by simpa only [decode,dif_pos good] using eq)⟩

noncomputable def model : Submodel C.limit.space.Carrier where
  trace := C.morphism
  value := C.At
  closed := {
    single := C.singleton_at
    subadd := by
      rintro x y _ ⟨cols,⟨n,a,rfl,ha⟩,⟨k,b,rfl,hb⟩,rfl⟩
      let f := C.between (Nat.le_max_left n k)
      let g := C.between (Nat.le_max_right n k)
      refine ⟨max n k,f.incl.toFun a + g.incl.toFun b,?_,
        (C.stage _).model.closed.subadd ⟨cols,f.word ha,g.word hb,rfl⟩⟩
      erw [(C.limit.incl _).map_add,C.coherent (Nat.le_max_left n k),C.coherent (Nat.le_max_right n k)]
    collect := by
      rintro e w ⟨n,b,h,ok⟩ parts ne p
      exact ⟨n,b,h,(C.stage n).model.closed.collect ok parts ne p⟩
    duplicate := by
      rintro e xs ⟨n,b,h,ok⟩
      exact ⟨n,b,h,(C.stage n).model.closed.duplicate ok⟩ }
  common := by
    rintro e w ⟨n,b,rfl,ok⟩
    exact ((C.stage n).model.common ok).trans (C.trace_incl n b).symm
  nonempty_words := by rintro _ _ ⟨n,_,_,ok⟩; exact (C.stage n).model.nonempty_words ok
  countable := C.countable_at

theorem expands (n) : Submodel.ExpandsAlong (C.limit.incl n) (C.stage n).model C.model := by
  intro a w dom
  refine ⟨?_,fun h => ⟨n,a,rfl,h⟩⟩
  rintro ⟨k,b,eq,ok⟩
  let f := C.between (Nat.le_max_left n k)
  let g := C.between (Nat.le_max_right n k)
  have same : g.incl.toFun b = f.incl.toFun a := (C.limit.incl _).injective
    ((C.coherent (Nat.le_max_right n k) b).trans (eq.trans (C.coherent (Nat.le_max_left n k) a).symm))
  exact (f.expand a w dom).mp (same ▸ g.word ok)

private theorem separate_pair (n) (a b : (C.stage n).space.Carrier)
    (spa : SpecialSplit.IsSpecial a)
    (eq : C.model.value ((C.limit.incl n).toFun a) = C.model.value ((C.limit.incl n).toFun b)) : a=b := by
  apply (C.stage n).separates a b spa
  funext w
  apply propext
  constructor
  · intro ha
    have h : C.model.value ((C.limit.incl n).toFun a) w := ⟨n,a,rfl,ha⟩
    rw [eq] at h
    exact (C.expands n b w (fun t ht => ⟨a,w,ha,ht⟩)).mp h
  · intro hb
    have h : C.model.value ((C.limit.incl n).toFun b) w := ⟨n,b,rfl,hb⟩
    rw [← eq] at h
    exact (C.expands n a w (fun t ht => ⟨b,w,hb,ht⟩)).mp h

noncomputable def terminal : Stage where
  space := C.limit.space
  model := C.model
  good := by
    rintro t ⟨_,w,⟨n,b,_,hb⟩,ht⟩
    exact (C.stage n).good t ⟨b,w,hb,ht⟩
  special := C.limit.specialGenerated (fun n => (C.stage n).special)
  separates x y sp h := by
    obtain ⟨n,a,b,rfl,rfl⟩ := C.commonStage x y
    have spa : SpecialSplit.IsSpecial a := by
      intro c he
      apply (C.limit.incl n).injective
      exact (sp _ (((C.limit.incl n).map_add _ _).symm.trans (congrArg (C.limit.incl n).toFun he))).trans
        (C.limit.incl n).map_zero.symm
    exact congrArg _ (C.separate_pair n a b spa h)

noncomputable def intoLimit (n) : Map (C.stage n) C.terminal := ⟨C.limit.incl n,C.expands n⟩

end Chain
end FaithfulBorel.RigidKetonen.PierceSubmodels.StageUnion

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.StageUnion

open DecompositionProfiles (total BinaryRefinement)
open IndependentSplit (Genuine)

inductive Request (A : Stage)
  | split (e : A.space.Carrier) (word : Word) (allowed : A.model.value e word)
  | matrix (a b c d : A.space.Carrier) (equation : a+b=c+d)

namespace Request
variable {A B D : Stage}

def transport (r : Request A) (f : Map A B) : Request B := match r with
  | .split e w ok => .split (f.incl.toFun e) w (f.word ok)
  | .matrix a b c d eq => .matrix (f.incl.toFun a) (f.incl.toFun b) (f.incl.toFun c) (f.incl.toFun d)
      ((f.incl.map_add _ _).symm.trans ((congrArg f.incl.toFun eq).trans (f.incl.map_add _ _)))

def Solved (r : Request A) (f : Map A B) : Prop := match r with
  | .split e w _ => ∃ xs, total xs=f.incl.toFun e ∧ xs.map B.model.trace.map=w
  | .matrix a b c d _ => ∃ p q r s, f.incl.toFun a=p+q ∧ f.incl.toFun b=r+s ∧
      f.incl.toFun c=p+r ∧ f.incl.toFun d=q+s

theorem of_transport (r : Request A) (f : Map A B) (g : Map B D)
    (h : (r.transport f).Solved g) : r.Solved (g.comp f) := by cases r <;> exact h

private theorem map_total (f : Map A B) (xs : List A.space.Carrier) :
    total (xs.map f.incl.toFun) = f.incl.toFun (total xs) := by
  induction xs with
  | nil => exact f.incl.map_zero.symm
  | cons a xs ih => simp only [List.map_cons,total,ih,f.incl.map_add]

theorem later (r : Request A) (f : Map A B) (g : Map B D) (h : r.Solved f) : r.Solved (g.comp f) := by
  cases r with
  | split e w _ =>
    obtain ⟨xs,sum,tr⟩ := h
    refine ⟨xs.map g.incl.toFun,(map_total g xs).trans (congrArg _ sum),?_⟩
    rw [List.map_map,←tr]
    exact List.map_congr_left (fun x _ => g.trace x)
  | matrix a b c d _ =>
    obtain ⟨p,q,r,s,hp,hq,hr,hs⟩ := h
    exact ⟨_,_,_,_,(congrArg g.incl.toFun hp).trans (g.incl.map_add _ _),
      (congrArg g.incl.toFun hq).trans (g.incl.map_add _ _),
      (congrArg g.incl.toFun hr).trans (g.incl.map_add _ _),
      (congrArg g.incl.toFun hs).trans (g.incl.map_add _ _)⟩

theorem congr (r : Request A) {f g : Map A B} (eq : ∀ a, f.incl.toFun a=g.incl.toFun a)
    (h : r.Solved f) : r.Solved g := by
  cases r with
  | split e w ok => simpa only [Solved,eq] using h
  | matrix a b c d eqn => simpa only [Solved,eq] using h

theorem countable (A : Stage) : CountableIndex (Request A) := by
  classical
  let natEnum : CountableIndex Nat := ⟨id,fun n => ⟨n,rfl⟩⟩
  obtain ⟨pair,hp⟩ := Submodel.enumerate_pairs natEnum
  let en := A.space.countable.choose
  let atPair (p : Nat×Nat) : Request A := let e := en p.1
                                         let v := (A.model.countable e).choose p.2
                                         .split e v.val v.property
  let split (n : Nat) := atPair (pair n)
  obtain ⟨quad,hq⟩ := Submodel.enumerate_pairs (Submodel.enumerate_pairs A.space.countable)
  let matrix (n : Nat) : Request A :=
    let z := quad n
    if h : z.1.1+z.1.2=z.2.1+z.2.2 then .matrix _ _ _ _ h else .matrix 0 0 0 0 rfl
  refine ⟨fun n => if (pair n).1=0 then split (pair n).2 else matrix (pair n).2,?_⟩
  intro req
  cases req with
  | split e w ok =>
    obtain ⟨i,rfl⟩ := A.space.countable.choose_spec e
    obtain ⟨j,hj⟩ := (A.model.countable (en i)).choose_spec ⟨w,ok⟩
    obtain ⟨k,hk⟩ := hp (i,j)
    obtain ⟨n,hn⟩ := hp (0,k)
    refine ⟨n,?_⟩
    simp only [hn,if_true]
    change split k = _
    unfold split
    rw [hk]
    unfold atPair
    have word : (((A.model.countable (en i)).choose j).val) = w := congrArg Subtype.val hj
    cases word
    rfl
  | matrix a b c d eq =>
    obtain ⟨k,hk⟩ := hq ((a,b),(c,d))
    obtain ⟨n,hn⟩ := hp (1,k)
    exact ⟨n,by simp [hn,matrix,hk,eq]⟩

end Request

/-- The local matrix extension is the elementary four-cell construction.
    All subsequent limit and tuple realization steps are proved below. -/
def MatrixStep : Prop := ∀ (A : Stage) (a b c d : A.space.Carrier) (eq : a+b=c+d),
  ∃ B : Stage, ∃ f : Map A B, (Request.matrix a b c d eq).Solved f

def OneStep : Prop := ∀ (A : Stage) (r : Request A), ∃ B : Stage, ∃ f : Map A B, r.Solved f

theorem oneStep (mat : MatrixStep) : OneStep := by
  intro A req
  cases req with
  | matrix a b c d eq => exact mat A a b c d eq
  | split e w ok =>
    obtain ⟨T⟩ := SplitWords.split_finite A.space A.model A.good e w ok
    obtain ⟨Q,expand,good,_,sep,_⟩ := IndependentSplit.separating_expansion T.model T.space.countable T.genuine
    let B : Stage := ⟨T.space,Q,good,T.generated A.special,sep⟩
    let f : Map A B := ⟨T.incl,fun a xs dom => by
      have hd : ∀ t ∈ xs, T.model.Domain t := by
        intro t ht
        obtain ⟨b,v,hv,hm⟩ := dom t ht
        exact ⟨_,v,(T.agree b).symm ▸ hv,hm⟩
      exact (expand _ _ hd).trans (by rw [T.agree])⟩
    refine ⟨B,f,T.pieces,T.sum,?_⟩
    exact (List.map_congr_left (fun x _ => expand.trace_eq x)).trans T.traces

private structure Above (A : Stage) where
  stage : Stage
  map : Map A stage

private noncomputable def advance (h : OneStep) {A : Stage} (r : Request A) (X : Above A) :
    {Y : Above A // ∃ g : Map X.stage Y.stage, Y.map = g.comp X.map ∧ r.Solved Y.map} := by
  let ex := h X.stage (r.transport X.map)
  let B := ex.choose
  let g : Map X.stage B := ex.choose_spec.choose
  exact ⟨⟨B,g.comp X.map⟩,g,rfl,r.of_transport X.map g ex.choose_spec.choose_spec⟩

private noncomputable def innerStage (h : OneStep) (A : Stage) : Nat → Above A
  | 0 => ⟨A,Map.id A⟩
  | n+1 => (advance h ((Request.countable A).choose n) (innerStage h A n)).val

private noncomputable def inner (h : OneStep) (A : Stage) : Chain where
  stage n := (innerStage h A n).stage
  step n := (advance h ((Request.countable A).choose n) (innerStage h A n)).property.choose

private theorem inner_comp (h : OneStep) (A : Stage) (n : Nat) :
    (innerStage h A (n+1)).map = ((inner h A).step n).comp (innerStage h A n).map :=
  (advance h ((Request.countable A).choose n) (innerStage h A n)).property.choose_spec.1

private theorem inner_solved (h : OneStep) (A : Stage) (n : Nat) :
    ((Request.countable A).choose n).Solved (innerStage h A (n+1)).map :=
  (advance h ((Request.countable A).choose n) (innerStage h A n)).property.choose_spec.2

private theorem inner_origin (h : OneStep) (A : Stage) (n : Nat) (a : A.space.Carrier) :
    (((inner h A).intoLimit n).incl.toFun ((innerStage h A n).map.incl.toFun a)) =
      ((inner h A).intoLimit 0).incl.toFun a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inner_comp]
    exact ((inner h A).limit.commute n _).trans ih

/-- One countable sequence deals with all requirements at the stage
    where that sequence starts. -/
theorem round (h : OneStep) (A : Stage) :
    ∃ B : Stage, ∃ f : Map A B, ∀ r : Request A, r.Solved f := by
  let C := inner h A
  refine ⟨C.terminal,C.intoLimit 0,?_⟩
  intro r
  obtain ⟨n,rfl⟩ := (Request.countable A).choose_spec r
  let req := (Request.countable A).choose n
  exact req.congr (inner_origin h A (n+1)) (req.later _ (C.intoLimit (n+1)) (inner_solved h A n))

private noncomputable def outerStage (h : OneStep) (A : Stage) : Nat → Stage
  | 0 => A
  | n+1 => (round h (outerStage h A n)).choose

private noncomputable def outer (h : OneStep) (A : Stage) : Chain where
  stage := outerStage h A
  step n := (round h (outerStage h A n)).choose_spec.choose

private theorem outer_solved (h : OneStep) (A : Stage) (n : Nat) (r : Request ((outer h A).stage n)) :
    r.Solved ((outer h A).step n) := (round h (outerStage h A n)).choose_spec.choose_spec r

/-- The second countable sequence also solves the requirements introduced
    at later stages. Its direct limit has actual binary refinement and
    realizes every one of its permitted tuples. -/
theorem saturate (mat : MatrixStep) (A : Stage) :
    ∃ B : Stage, ∃ _ : Map A B, BinaryRefinement B.space.Carrier ∧
      ∀ e w, B.model.value e w → ∃ xs, total xs=e ∧ xs.map B.model.trace.map=w := by
  let h := oneStep mat
  let C := outer h A
  refine ⟨C.terminal,C.intoLimit 0,C.limit.binaryRefinement (fun n a b c d eq =>
    outer_solved h A n (.matrix a b c d eq)),?_⟩
  rintro e w ⟨n,a,rfl,ok⟩
  let r : Request (C.stage n) := .split a w ok
  exact r.congr (g := C.intoLimit n) (fun x => C.limit.commute n x)
    (r.later (C.step n) (C.intoLimit (n+1)) (outer_solved h A n r))

end FaithfulBorel.RigidKetonen.PierceSubmodels.StageUnion

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

open IndependentSplit (natGerm natGerm_add natGerm_eq TendsToInfinity)
open MatrixRefinement (Matrix Balanced weighted)
open DoubleTrace (Germ)

/-- The row margins occupy a,b and the column margins c,d. -/
structure NaturalMargins where
  seq : Matrix (Nat → Nat)
  large : TendsToInfinity seq.a ∧ TendsToInfinity seq.b ∧ TendsToInfinity seq.c ∧ TendsToInfinity seq.d
  compatible : ∃ n, ∀ k ≥ n, seq.a k + seq.b k = seq.c k + seq.d k

def reserve (s : NaturalMargins) (k : Nat) :=
  min (min (s.seq.a k) (s.seq.b k)) (min (s.seq.c k) (s.seq.d k))

theorem reserve_large (s : NaturalMargins) : TendsToInfinity (reserve s) := by
  intro v
  obtain ⟨a,ha⟩ := s.large.1 v
  obtain ⟨b,hb⟩ := s.large.2.1 v
  obtain ⟨c,hc⟩ := s.large.2.2.1 v
  obtain ⟨d,hd⟩ := s.large.2.2.2 v
  refine ⟨max (max a b) (max c d),fun k hk => ?_⟩
  exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨ha k (by omega),hb k (by omega)⟩,
    Nat.le_min.mpr ⟨hc k (by omega),hd k (by omega)⟩⟩

def residual (s : NaturalMargins) (k : Nat) : Matrix Nat :=
  let t := reserve s k
  let a := s.seq.a k - t
  let b := s.seq.b k - t
  let c := s.seq.c k - t
  let x := min a c
  ⟨x,a-x,c-x,b-(c-x)⟩

theorem residual_margins (s : NaturalMargins) {k}
    (h : s.seq.a k + s.seq.b k = s.seq.c k + s.seq.d k) :
    let q := residual s k
    let t := reserve s k
    q.a + q.b + t = s.seq.a k ∧ q.c + q.d + t = s.seq.b k ∧
    q.a + q.c + t = s.seq.c k ∧ q.b + q.d + t = s.seq.d k := by
  dsimp [residual,reserve]
  omega

abbrev seqG := Matrix (Nat → Nat)

def extendAlphabet (old : Nat → Nat → Nat) (s : NaturalMargins) : Nat → Nat → Nat
  | 0 => fun k => (residual s k).a
  | 1 => fun k => (residual s k).b
  | 2 => fun k => (residual s k).c
  | 3 => fun k => (residual s k).d
  | i+4 => old i

noncomputable def coords (old : Nat → Nat → Nat) (s : NaturalMargins) : seqG :=
  let l := IndependentSplit.leftPart (extendAlphabet old s) (reserve s)
  let r := IndependentSplit.rightPart (extendAlphabet old s) (reserve s)
  ⟨fun k => (residual s k).a+l k, fun k => (residual s k).b+r k,
   fun k => (residual s k).c+r k, fun k => (residual s k).d+l k⟩

theorem coords_large (old) (s : NaturalMargins) :
    let v := coords old s
    TendsToInfinity v.a ∧ TendsToInfinity v.b ∧ TendsToInfinity v.c ∧ TendsToInfinity v.d := by
  obtain ⟨hl,hr⟩ := IndependentSplit.parts_positive (extendAlphabet old s) (reserve_large s)
  have aux (b f : Nat → Nat) (h : TendsToInfinity f) : TendsToInfinity (fun k => b k+f k) := by
    intro n
    obtain ⟨k,hk⟩ := h n
    exact ⟨k,fun j hj => Nat.le_trans (hk j hj) (Nat.le_add_left _ _)⟩
  exact ⟨aux _ _ hl,aux _ _ hr,aux _ _ hr,aux _ _ hl⟩

theorem coords_margins (old) (s : NaturalMargins) :
    let v := coords old s
    natGerm s.seq.a = natGerm v.a + natGerm v.b ∧ natGerm s.seq.b = natGerm v.c + natGerm v.d ∧
    natGerm s.seq.c = natGerm v.a + natGerm v.c ∧ natGerm s.seq.d = natGerm v.b + natGerm v.d := by
  obtain ⟨n,hn⟩ := s.compatible
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> rw [← natGerm_add] <;> apply natGerm_eq.mpr <;> refine ⟨n,fun k hk => ?_⟩ <;>
    have hm := residual_margins s (hn k hk) <;>
    have hs := IndependentSplit.parts_sum (extendAlphabet old s) (reserve s) k <;>
    dsimp only [coords] <;> dsimp only at hm <;> omega

private theorem rep_sum (n x : Nat) : (List.replicate n x).sum = n*x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

private theorem append_sum (xs ys : List Nat) : (xs++ys).sum = xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.add_assoc]

private def leftExpr (i : Nat) (r : Matrix Nat) : IndependentSplit.Expression :=
  ⟨(i+4) :: (List.replicate r.a 0 ++ List.replicate r.b 1 ++
    List.replicate r.c 2 ++ List.replicate r.d 3),r.a+r.d,r.b+r.c⟩

private def rightExpr (j : Nat) : IndependentSplit.Expression := ⟨[j+4],0,0⟩

private theorem copies_nat (f : Nat → Nat) (n : Nat) :
    SpecialSplit.copies (natGerm f) n = natGerm (fun k => n*f k) := by
  induction n with
  | zero => exact Quotient.sound ⟨0,fun _ _ => by change some 0 = some (0 * _); simp⟩
  | succ n ih =>
    simp only [SpecialSplit.copies,ih,← natGerm_add,Nat.succ_mul]


theorem generic (old) (s : NaturalMargins) (i j : Nat) (r : Matrix Nat)
    (h : natGerm (old i) + weighted
      ⟨natGerm (coords old s).a,natGerm (coords old s).b,
       natGerm (coords old s).c,natGerm (coords old s).d⟩ r = natGerm (old j)) : Balanced r := by
  suffices h' : _ by
    simpa only [leftExpr,rightExpr,Nat.zero_add,Nat.add_zero,Balanced] using
      (IndependentSplit.equal_slope (extendAlphabet old s) (reserve s) (reserve_large s)
        (leftExpr i r) (rightExpr j) h')
  rw [MatrixRefinement.weighted,copies_nat,copies_nat,copies_nat,copies_nat] at h
  simp only [← natGerm_add] at h
  obtain ⟨n,hn⟩ := natGerm_eq.mp h
  refine natGerm_eq.mpr ⟨n,fun k hk => ?_⟩
  have eq := hn k hk
  change IndependentSplit.evaluate _ _ _ _ _ = IndependentSplit.evaluate _ _ _ _ _
  simp only [IndependentSplit.evaluate,IndependentSplit.original,leftExpr,rightExpr,
    List.map_cons,List.map_append,List.map_replicate,List.map_nil,List.sum_cons,List.sum_nil,
    append_sum,rep_sum,Nat.zero_mul,Nat.add_zero,extendAlphabet]
  dsimp [coords] at eq
  simp only [Nat.mul_add] at eq
  simp only [Nat.add_mul]
  unfold IndependentSplit.rightPart at eq
  omega

end FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

open IndependentSplit (natGerm natGerm_add natGerm_eq TendsToInfinity)
open MatrixRefinement (Matrix)
open DoubleTrace (Germ)
open InitialSubmodel (w)
open SplitWords (Good)

theorem add_full (x : Germ) : x+w=w := by
  induction x using Quotient.inductionOn with
  | _ v => exact (DoubleTrace.germ_add _ _).symm.trans (congrArg _ (DoubleTrace.plus_full v))

theorem full_add (x : Germ) : w+x=w := (MonoidLaws.add_comm _ _).trans (add_full x)

private theorem finiteRep {x : Germ} (good : Good x) (nonzero : x≠0) :
    ∃ f, TendsToInfinity f ∧ (x ≠ w → natGerm f = x) := by
  obtain ⟨u,rfl⟩ := good
  rcases IndependentSplit.decompose_genuine u with h | h | ⟨f,hf,large⟩
  · exact ⟨id,fun n => ⟨n,fun _ hk => hk⟩,fun hn => False.elim (hn h)⟩
  · exact False.elim (nonzero h)
  · exact ⟨f,large,fun _ => hf⟩

/-- Give numerical representatives to all finite margins and put enough
temporary mass in one infinite margin on either side to balance the totals. -/
theorem surrogates {a b c d : Germ} (ha : Good a) (hb : Good b) (hc : Good c) (hd : Good d)
    (na : a≠0) (nb : b≠0) (nc : c≠0) (nd : d≠0) (eq : a+b=c+d) :
    ∃ s : NaturalMargins,
      (a≠w → natGerm s.seq.a=a) ∧ (b≠w → natGerm s.seq.b=b) ∧
      (c≠w → natGerm s.seq.c=c) ∧ (d≠w → natGerm s.seq.d=d) := by
  classical
  obtain ⟨A,hA,eA⟩ := finiteRep ha na
  obtain ⟨B,hB,eB⟩ := finiteRep hb nb
  obtain ⟨C,hC,eC⟩ := finiteRep hc nc
  obtain ⟨D,hD,eD⟩ := finiteRep hd nd
  have aug (f g : Nat → Nat) (h : TendsToInfinity f) : TendsToInfinity (fun k => f k+g k) := by
    intro n
    obtain ⟨N,hN⟩ := h n
    exact ⟨N,fun k hk => Nat.le_trans (hN k hk) (Nat.le_add_right _ _)⟩
  by_cases ht : a+b=w
  · have rows := SplitWords.full_prime ha hb ht
    have cols := SplitWords.full_prime hc hd (eq.symm.trans ht)
    let X := if a=w then fun k => A k+(C k+D k) else A
    let Y := if a=w then B else fun k => B k+(C k+D k)
    let U := if c=w then fun k => C k+(A k+B k) else C
    let V := if c=w then D else fun k => D k+(A k+B k)
    let s : NaturalMargins := {
      seq := ⟨X,Y,U,V⟩
      large := by
        refine ⟨?_,?_,?_,?_⟩
        · dsimp only [X]; split <;> first | exact aug _ _ hA | exact hA
        · dsimp only [Y]; split <;> first | exact aug _ _ hB | exact hB
        · dsimp only [U]; split <;> first | exact aug _ _ hC | exact hC
        · dsimp only [V]; split <;> first | exact aug _ _ hD | exact hD
      compatible := ⟨0,fun k _ => by
        dsimp only [X,Y,U,V]
        by_cases aa : a=w <;> by_cases cc : c=w <;> simp only [aa,cc,if_true,if_false] <;> omega⟩ }
    refine ⟨s,?_,?_,?_,?_⟩
    · intro ne; simpa [s,X,ne] using eA ne
    · intro ne; simpa [s,Y,rows.resolve_right ne] using eB ne
    · intro ne; simpa [s,U,ne] using eC ne
    · intro ne; simpa [s,V,cols.resolve_right ne] using eD ne
  · have an : a≠w := fun h => ht (h ▸ full_add b)
    have bn : b≠w := fun h => ht (h ▸ add_full a)
    have cn : c≠w := fun h => ht (eq.trans (h ▸ full_add d))
    have dn : d≠w := fun h => ht (eq.trans (h ▸ add_full c))
    have compat : natGerm (fun k => A k+B k)=natGerm (fun k => C k+D k) := by
      rw [natGerm_add,natGerm_add,eA an,eB bn,eC cn,eD dn,eq]
    exact ⟨⟨⟨A,B,C,D⟩,⟨hA,hB,hC,hD⟩,natGerm_eq.mp compat⟩,eA,eB,eC,eD⟩

noncomputable def marked (row col : Germ) (f : Nat → Nat) : Germ := by
  classical
  exact if row=w ∧ col=w then w else natGerm f

theorem marked_good (a b : Germ) (f : Nat → Nat) (large : TendsToInfinity f) :
    Good (marked a b f) := by
  unfold marked
  split
  · exact ⟨⟨DoubleTrace.full,Or.inr (Or.inl ⟨rfl,0,fun _ _ => rfl⟩)⟩,rfl⟩
  · exact ⟨⟨IndependentSplit.raw f,IndependentSplit.genuine _ large⟩,rfl⟩

theorem marked_nz (a b : Germ) (f : Nat → Nat) (large : TendsToInfinity f) :
    marked a b f ≠ 0 := by
  unfold marked
  split
  · exact InitialSubmodel.w_ne_zero
  · exact IndependentSplit.positive large

theorem marked_comm (a b : Germ) (f) : marked a b f=marked b a f := by
  classical
  simp only [marked,and_comm]

theorem marked_row {a c d : Germ} {A X Y : Nat → Nat}
    (ha : a≠w → natGerm A=a) (hv : natGerm A=natGerm X+natGerm Y)
    (full_mate : a=w → c=w ∨ d=w) :
    a=marked a c X + marked a d Y := by
  classical
  by_cases h : a=w
  · rcases full_mate h with u | u
    · simp only [marked,h,u,and_self,if_true,full_add]
    · simp only [marked,h,u,and_self,if_true,add_full]
  · simpa only [marked,h,false_and,if_false] using (ha h).symm.trans hv

end FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

open IndependentSplit (natGerm)
open MatrixRefinement (Matrix Balanced weighted)
open DoubleTrace (Germ)
open InitialSubmodel (w)
open SplitWords (Good)
open PierceMatrix (Margins Assignment)
open SpecialSplit (copies Morphism)

/-- Countably many numerical representatives cover all the non-full
coordinates occurring in the old submodel. -/
theorem enumerate_finite {M : Type} [Add M] [Zero M] (P : Submodel M)
    (count : CountableIndex M) (valid : IndependentSplit.Genuine P) :
    ∃ old : Nat → Nat → Nat, ∀ t, P.Domain t → t ≠ w → ∃ i, natGerm (old i)=t := by
  classical
  let C := enumerateCoordinates (τ := P.trace.map) (seed := P.value) count (by
    intro e
    obtain ⟨enum,hs⟩ := P.countable e
    exact ⟨fun n => some (enum n).val, fun xs hx => (hs ⟨xs,hx⟩).elim fun n hn =>
      ⟨n,congrArg (fun v : {w // P.value e w} => some v.val) hn⟩⟩)
  let old (i : Nat) : Nat → Nat := if h : ∃ u, natGerm u = C.atom i then h.choose else fun _ => 0
  refine ⟨old,fun t ht hn => ?_⟩
  obtain ⟨u,hu⟩ := valid t ht
  obtain ⟨e,xs,he,ht⟩ := ht
  obtain ⟨i,hi⟩ := C.letter he t ht
  have ex : ∃ v, natGerm v = C.atom i := by
    rcases IndependentSplit.decompose_genuine u with h | h | ⟨v,hv,_⟩
    · exact False.elim (hn (hu.symm.trans h))
    · exact ⟨fun _ => 0,(show natGerm (fun _ => 0)=0 from Quotient.sound ⟨0,fun _ _ => rfl⟩).trans
        (h.symm.trans (hu.trans hi.symm))⟩
    · exact ⟨v,hv.trans (hu.trans hi.symm)⟩
  exact ⟨i,by simpa only [old,dif_pos ex] using ex.choose_spec.trans hi⟩

private theorem finite_parts {x y : Germ} (h : x+y≠w) : x≠w ∧ y≠w :=
  ⟨fun he => h (he ▸ full_add y),fun he => h (he ▸ add_full x)⟩

private theorem unmark {a b f n} (h : copies (marked a b f) n ≠ w) :
    copies (marked a b f) n = copies (natGerm f) n := by
  classical
  unfold marked at *
  by_cases both : a=w ∧ b=w
  · simp only [both,if_true] at *
    cases n with
    | zero => rfl
    | succ n => exact False.elim (h (add_full _))
  · simp only [both,if_false]

/-- The trace assignment consists of genuine nonzero cells with the
prescribed margins. Equality to a finite old coordinate forces equal
diagonal and off-diagonal coefficient sums. -/
structure IndependentAssignment {M : Type} [Add M] [Zero M] (P : Submodel M) (D : Margins M) where
  assignment : Assignment D Germ
  agrees : assignment.map = P.trace.map
  good : Good assignment.cells.a ∧ Good assignment.cells.b ∧ Good assignment.cells.c ∧ Good assignment.cells.d
  balanced : ∀ {x y : Germ}, P.Domain x → P.Domain y → y≠w → ∀ r,
    x+weighted assignment.cells r=y → Balanced r

noncomputable def independent_assignment {M : Type} [Add M] [Zero M]
    (P : Submodel M) (count : CountableIndex M) (valid : IndependentSplit.Genuine P)
    (D : Margins M) : IndependentAssignment P D := by
  classical
  apply Classical.choice

  let a := P.trace.map D.values.a
  let b := P.trace.map D.values.b
  let c := P.trace.map D.values.c
  let d := P.trace.map D.values.d
  have traceGood (x : M) : Good (P.trace.map x) := valid _ ⟨x,[_],P.closed.single x,by simp⟩
  have ne {x : M} (hx : x≠0) : P.trace.map x≠0 := fun h => hx (P.trace.reflectZero x h)
  have eq : a+b=c+d := (P.trace.add _ _).symm.trans ((congrArg P.trace.map D.equation).trans (P.trace.add _ _))
  obtain ⟨s,ha,hb,hc,hd⟩ := surrogates (traceGood _) (traceGood _) (traceGood _) (traceGood _)
    (ne D.positive.1) (ne D.positive.2.1) (ne D.positive.2.2.1) (ne D.positive.2.2.2) eq
  obtain ⟨old,enumerated⟩ := enumerate_finite P count valid
  let v := coords old s
  let cells : Matrix Germ := ⟨marked a c v.a,marked a d v.b,marked b c v.c,marked b d v.d⟩
  have rowsFull (h : c+d=w) := SplitWords.full_prime (traceGood D.values.a) (traceGood D.values.b) (eq.trans h)
  have colsFull (h : a+b=w) := SplitWords.full_prime (traceGood D.values.c) (traceGood D.values.d) (eq.symm.trans h)
  obtain ⟨eA,eB,eC,eD⟩ := coords_margins old s
  obtain ⟨lA,lB,lC,lD⟩ := coords_large old s
  let H : Assignment D Germ := {
    map := P.trace.map
    map_zero := P.trace.zero
    reflect_zero := P.trace.reflectZero
    map_add := P.trace.add
    cells := cells
    nz := ⟨marked_nz _ _ _ lA,marked_nz _ _ _ lB,marked_nz _ _ _ lC,marked_nz _ _ _ lD⟩
    row₀ := marked_row ha eA fun h => colsFull (h ▸ full_add b)
    row₁ := marked_row hb eB fun h => colsFull (h ▸ add_full a)
    col₀ := by
      change c=marked a c _ + marked b c _
      rw [marked_comm a c,marked_comm b c]
      exact marked_row hc eC fun h => rowsFull (h ▸ full_add d)
    col₁ := by
      change d=marked a d _ + marked b d _
      rw [marked_comm a d,marked_comm b d]
      exact marked_row hd eD fun h => rowsFull (h ▸ add_full c) }
  refine ⟨⟨H,rfl,⟨marked_good _ _ _ lA,marked_good _ _ _ lB,marked_good _ _ _ lC,marked_good _ _ _ lD⟩,?_⟩⟩
  intro x y hx hy yn r he
  have nf := finite_parts (fun eq => yn (he.symm.trans eq))
  obtain ⟨i,hi⟩ := enumerated x hx nf.1
  obtain ⟨j,hj⟩ := enumerated y hy yn
  have hd := finite_parts nf.2
  have hc := finite_parts hd.1
  have hab := finite_parts hc.1
  apply generic old s i j r
  rw [hi,hj,← he]
  apply congrArg (x+·)
  change _ = copies (marked a c v.a) _ + copies (marked a d v.b) _ +
    copies (marked b c v.c) _ + copies (marked b d v.d) _
  rw [unmark hab.1,unmark hab.2,unmark hc.2,unmark hd.2]
  rfl

end FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

open PierceMatrix (Margins Assignment Extension old)
open MatrixRefinement (Matrix weighted)
open SplitWords (Good good_add)
open IndependentSplit (Genuine)
open DoubleTrace (Germ)
open SpecialSplit (copies Morphism)
open DecompositionProfiles (total)

variable {M : Type} [Add M] [Zero M] [MonoidLaws M] {P : Submodel M} {D : Margins M}
variable (I : IndependentAssignment P D)

def liftTrace : Morphism (Extension D) Germ :=
  ⟨I.assignment.lift,I.assignment.lift_zero,I.assignment.lift_add,I.assignment.lift_reflects_zero⟩

theorem lift_old (e : M) : (liftTrace I).map (old D e)=P.trace.map e := by
  change I.assignment.lift (old D e)=P.trace.map e
  rw [I.assignment.lift_old,I.agrees]

private theorem good_copies {x : Germ} (hx : Good x) (n : Nat) : Good (copies x n) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih => exact good_add ih hx

theorem lift_good (valid : Genuine P) (x : Extension D) : Good ((liftTrace I).map x) := by
  obtain ⟨g,r,rfl⟩ := PierceMatrix.generated D x
  rw [PierceMatrix.cells_weight,(liftTrace I).add,lift_old]
  change Good (P.trace.map g + I.assignment.lift (PierceMatrix.bare D r))
  rw [I.assignment.lift_bare]
  refine good_add (valid _ ⟨g,[_],P.closed.single g,by simp⟩) ?_
  exact good_add (good_add (good_add (good_copies I.good.1 _) (good_copies I.good.2.1 _))
    (good_copies I.good.2.2.1 _)) (good_copies I.good.2.2.2 _)

def matrixSeed (P : Submodel M) (D : Margins M) : Value (Extension D) :=
  fun x xs => ∃ e, old D e=x ∧ P.value e xs

noncomputable def liftedModel (count : CountableIndex M) : Submodel (Extension D) := by
  classical
  let τ := liftTrace I
  refine fromSeeds τ (matrixSeed P D) (PierceMatrix.countable D count) ?_ ?_ ?_
  · intro x
    by_cases hx : ∃ e, old D e=x
    · obtain ⟨e,rfl⟩ := hx
      obtain ⟨enum,surj⟩ := P.countable e
      refine ⟨fun i => some (enum i).val,?_⟩
      rintro xs ⟨b,hb,h⟩
      have eq := PierceMatrix.old_injective D hb
      subst b
      obtain ⟨k,hk⟩ := surj ⟨xs,h⟩
      exact ⟨k,congrArg (fun z : {vs // P.value e vs} => some z.val) hk⟩
    · exact ⟨fun _ => none,fun _ ⟨e,h,_⟩ => False.elim (hx ⟨e,h⟩)⟩
  · rintro _ xs ⟨e,rfl,h⟩
    exact (P.common h).trans (lift_old I e).symm
  · rintro _ xs ⟨e,_,h⟩
    exact P.nonempty_words h

theorem lifted_contains (count) {e xs} (h : P.value e xs) :
    (liftedModel I count).value (old D e) xs := Generated.given ⟨e,rfl,h⟩

theorem lifted_genuine (count) (valid : Genuine P) : Genuine (liftedModel I count) := by
  rintro t ⟨x,xs,h,ht⟩
  change Generated (liftTrace I).map (matrixSeed P D) x xs at h
  suffices allGood : ∀ t ∈ xs, Good t by exact allGood t ht
  clear ht t
  induction h with
  | single x => intro t ht; simpa only [List.mem_singleton.mp ht] using lift_good I valid x
  | given h =>
    obtain ⟨g,_,h⟩ := h
    exact fun t ht => valid _ ⟨g,_,h,ht⟩
  | sum cols _ _ ih jh =>
    rintro t ht
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
    exact good_add (ih _ (List.mem_map.mpr ⟨c,hc,rfl⟩)) (jh _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  | collect groups _ perm _ ih =>
    rintro t ht
    obtain ⟨grp,hg,rfl⟩ := List.mem_map.mp ht
    exact SplitWords.good_total grp fun v hv => ih v (perm.mem_iff.mp (List.mem_flatten.mpr ⟨grp,hg,hv⟩))
  | duplicate _ ih => intro t ht; apply ih; simpa using ht

end FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

open MatrixRefinement (Matrix weighted)
open PierceMatrix (Grid Margins old cells Extension merge empty)
open DoubleTrace (Germ)
open DecompositionProfiles (total)

scoped instance : Add Grid := ⟨merge⟩
scoped instance : Zero Grid := ⟨empty⟩
scoped instance : MonoidLaws Grid where
  add_comm := PierceMatrix.merge_comm
  add_assoc := PierceMatrix.merge_assoc
  zero_add := PierceMatrix.empty_merge
  add_zero := PierceMatrix.merge_empty
  conical a b eq := by
    change merge a b=empty at eq
    change a=empty ∧ b=empty
    obtain ⟨e₁,e₂,e₃,e₄⟩ := Matrix.mk.inj eq
    constructor <;> apply PierceMatrix.grid_ext <;> dsimp [merge,empty] at * <;> omega

local instance {A : Type} [Add A] [Zero A] [MonoidLaws A] : Std.Associative (α := A) (·+·) :=
  ⟨MonoidLaws.add_assoc⟩
local instance {A : Type} [Add A] [Zero A] [MonoidLaws A] : Std.Commutative (α := A) (·+·) :=
  ⟨MonoidLaws.add_comm⟩

theorem total_append' {A : Type} [Add A] [Zero A] [MonoidLaws A] (xs ys : List A) :
    total (xs++ys)=total xs+total ys := by
  induction xs with
  | nil => exact (MonoidLaws.zero_add _).symm
  | cons x xs ih => change x+total (xs++ys)=(x+total xs)+total ys; rw [ih,MonoidLaws.add_assoc]

theorem total_perm' {A : Type} [Add A] [Zero A] [MonoidLaws A] {xs ys : List A} (p : xs.Perm ys) :
    total xs=total ys := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact congrArg (a+·) ih
  | swap a b _ => dsimp [total]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

theorem total_blocks {A : Type} [Add A] [Zero A] [MonoidLaws A] (gs : List (List A)) :
    total (gs.map total)=total gs.flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,total,List.flatten_cons,total_append',ih]

theorem total_pair {A B : Type} [Add B] [Zero B] [MonoidLaws B] (f g : A → B) (xs : List A) :
    total (xs.map (fun x => f x+g x))=total (xs.map f)+total (xs.map g) := by
  induction xs with
  | nil => exact (MonoidLaws.zero_add _).symm
  | cons x xs ih => simp only [List.map_cons,total,ih]; ac_rfl

/-- Each output column retains the actual number of matrix generators
assigned to it, even when a full letter is duplicated into it. -/
structure Column where
  base : Germ
  counts : Grid
  out : Germ

def sumCounts (cs : List Column) : Grid := total (cs.map Column.counts)
def columnPlus (u v : Column) : Column := ⟨u.base+v.base,u.counts+v.counts,u.out+v.out⟩
def collectColumn (gs : List Column) : Column :=
  ⟨total (gs.map Column.base),sumCounts gs,total (gs.map Column.out)⟩

def Valid (g : Matrix Germ) (c : Column) : Prop :=
  c.base+weighted g c.counts=c.out ∨ c.out=InitialSubmodel.w

theorem valid_plus {g u v} (x : Valid g u) (y : Valid g v) : Valid g (columnPlus u v) := by
  rcases x with x | x <;> rcases y with y | y
  · left
    change (u.base+v.base)+weighted g (merge u.counts v.counts)=u.out+v.out
    rw [PierceMatrix.weighted_merge,← x,← y]
    ac_rfl
  · right; change u.out+v.out=_; rw [y,add_full]
  · right; change u.out+v.out=_; rw [x,full_add]
  · right; change u.out+v.out=_; rw [x,full_add]

theorem valid_collect {g cs} (h : ∀ c ∈ cs, Valid g c) : Valid g (collectColumn cs) := by
  induction cs with
  | nil => left; exact MonoidLaws.zero_add _ |>.trans (PierceMatrix.weighted_empty g)
  | cons c cs ih =>
    change Valid g (columnPlus c (collectColumn cs))
    exact valid_plus (g := g) (u := c) (v := collectColumn cs) (h c (by simp)) (ih (fun v hv => h v (by simp [hv])))

theorem align_columns {α β γ δ : Type} (f : α → γ) (g : β → δ) (xs : List α) (ys : List β)
    (out : List (γ × δ)) (hf : xs.map f=out.map Prod.fst) (hg : ys.map g=out.map Prod.snd) :
    ∃ zs : List (α × β), zs.map Prod.fst=xs ∧ zs.map Prod.snd=ys ∧
      zs.map (fun z => (f z.1,g z.2))=out := by
  induction out generalizing xs ys with
  | nil => exact ⟨[],(List.map_eq_nil_iff.mp hf).symm,(List.map_eq_nil_iff.mp hg).symm,rfl⟩
  | cons c cs ih =>
    cases xs with
    | nil => cases hf
    | cons x xs =>
      cases ys with
      | nil => cases hg
      | cons y ys =>
        obtain ⟨hf,hfs⟩ := List.cons.inj hf
        obtain ⟨hg,hgs⟩ := List.cons.inj hg
        obtain ⟨zs,p,q,e⟩ := ih xs ys hfs hgs
        exact ⟨(x,y)::zs,by simp [p],by simp [q],by simp [hf,hg,e]⟩

variable {M : Type} [Add M] [Zero M] [MonoidLaws M] {P : Submodel M} {D : Margins M}
variable (I : IndependentAssignment P D)

/-- Certificates are upper bounds on the generated word family. On
finite coordinates they give exact arithmetic equalities. -/
def Certificate (x : Extension D) (xs : Word) : Prop :=
  ∃ g cs, P.value g (cs.map Column.base) ∧ old D g + weighted (cells D) (sumCounts cs)=x ∧
    cs.map Column.out=xs ∧ ∀ c ∈ cs, Valid I.assignment.cells c

theorem certificate_single (x : Extension D) : Certificate I x [(liftTrace I).map x] := by
  obtain ⟨g,r,he⟩ := PierceMatrix.generated D x
  let c : Column := ⟨P.trace.map g,r,(liftTrace I).map x⟩
  refine ⟨g,[c],P.closed.single _,?_,rfl,?_⟩
  · simpa only [sumCounts,List.map_cons,List.map_nil,total,MonoidLaws.add_zero] using he.symm
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    left
    dsimp only [c]
    conv => rhs; rw [he,PierceMatrix.cells_weight,(liftTrace I).add,lift_old]
    rw [show (liftTrace I).map (PierceMatrix.bare D r)=_ from I.assignment.lift_bare r]

theorem certificate_old {e xs} (h : P.value e xs) : Certificate I (old D e) xs := by
  let mk := fun v : Germ => (⟨v,empty,v⟩ : Column)
  have sum0 : sumCounts (xs.map mk)=empty := by
    clear h
    induction xs with
    | nil => rfl
    | cons t ts ih => change merge empty (sumCounts (ts.map mk))=empty; rw [ih,PierceMatrix.empty_merge]
  refine ⟨e,xs.map mk,by simpa [mk,Function.comp_def] using h,?_,by simp [mk,Function.comp_def],?_⟩
  · rw [sum0,PierceMatrix.weighted_empty,MonoidLaws.add_zero]
  · intro c hc
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
    exact Or.inl (by simp [mk,PierceMatrix.weighted_empty,MonoidLaws.add_zero])

theorem certificate_sum {x y} (cols : List (Germ × Germ))
    (hx : Certificate I x (cols.map Prod.fst)) (hy : Certificate I y (cols.map Prod.snd)) :
    Certificate I (x+y) (cols.map (fun c => c.1+c.2)) := by
  obtain ⟨a,as,ha,ia,oa,va⟩ := hx
  obtain ⟨b,bs,hb,ib,ob,vb⟩ := hy
  obtain ⟨zs,zl,zr,ze⟩ := align_columns Column.out Column.out as bs cols oa ob
  let out := fun z : Column × Column => columnPlus z.1 z.2
  let input := fun z : Column × Column => (z.1.base,z.2.base)
  have basemap (t : Column → Germ) : (zs.map (fun z => t z.1))=as.map t ∧
      (zs.map (fun z => t z.2))=bs.map t := ⟨by rw [← zl]; simp,by rw [← zr]; simp⟩
  obtain ⟨l,r⟩ := basemap Column.base
  refine ⟨a+b,zs.map out,P.closed.subadd ⟨zs.map input,?_,?_,?_⟩,?_,?_,?_⟩
  · simpa [input,List.map_map,Function.comp_def,l] using ha
  · simpa [input,List.map_map,Function.comp_def,r] using hb
  · simp [input,out,columnPlus,List.map_map,Function.comp_def]
  · rw [← ia,← ib,PierceMatrix.old_add]
    have sum : sumCounts (zs.map out)=merge (sumCounts as) (sumCounts bs) := by
      change total ((zs.map out).map Column.counts)=_
      simp only [List.map_map,Function.comp_def,out,columnPlus]
      rw [total_pair,← zl,← zr]
      simp only [sumCounts,List.map_map,Function.comp_def]
      rfl
    rw [sum,PierceMatrix.weighted_merge]; ac_rfl
  · rw [← ze]
    simp [out,columnPlus,List.map_map,Function.comp_def]
  · intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    apply valid_plus
    · exact va _ (zl ▸ List.mem_map.mpr ⟨z,hz,rfl⟩)
    · exact vb _ (zr ▸ List.mem_map.mpr ⟨z,hz,rfl⟩)

end FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

open MatrixRefinement (weighted)
open PierceMatrix (Grid Margins old cells Extension merge empty)
open DoubleTrace (Germ)
open DecompositionProfiles (total)
open InitialSubmodel (w)
open WordRefinement (Collect)

variable {M : Type} [Add M] [Zero M] [MonoidLaws M] {P : Submodel M} {D : Margins M}
variable (I : IndependentAssignment P D)

theorem certificate_collect {x xs out} (h : Certificate I x xs) (op : Collect xs out) :
    Certificate I x out := by
  obtain ⟨g,cs,hg,idx,rfl,valid⟩ := h
  obtain ⟨parts,ne,perm,rfl⟩ := op
  obtain ⟨zs,zperm,zo⟩ := WordRefinement.lift_perm Column.out perm
  obtain ⟨gs,gflat,gm⟩ := WordRefinement.split_blocks Column.out parts zs zo
  have gn : gs≠[] := by rintro rfl; exact ne gm.symm
  refine ⟨g,gs.map collectColumn,?_,?_,?_,?_⟩
  · have h := P.closed.collect hg (gs.map (List.map Column.base)) (by simpa using gn) (by
      rw [WordRefinement.flatten_map,gflat]
      exact zperm.map _)
    simpa only [collectColumn,List.map_map,Function.comp_def] using h
  · have sg : sumCounts (gs.map collectColumn)=sumCounts cs := by
      unfold sumCounts
      change total ((gs.map collectColumn).map Column.counts)=total (cs.map Column.counts)
      have e := total_blocks (gs.map (List.map Column.counts))
      rw [WordRefinement.flatten_map,gflat,total_perm' (zperm.map Column.counts)] at e
      simpa only [collectColumn,sumCounts,List.map_map,Function.comp_def] using e
    rw [sg,idx]
  · rw [← gm]
    simp [collectColumn,List.map_map,Function.comp_def]
  · intro c hc
    obtain ⟨us,hu,rfl⟩ := List.mem_map.mp hc
    apply valid_collect
    intro t ht
    apply valid
    apply zperm.mem_iff.mp
    rw [← gflat]
    exact List.mem_flatten.mpr ⟨us,hu,ht⟩

theorem certificate_dup {x xs} (h : Certificate I x (w::xs)) :
    Certificate I x (w::w::xs) := by
  obtain ⟨g,cs,oldval,idx,outs,valid⟩ := h
  let extra : Column := ⟨0,empty,w⟩
  refine ⟨g,extra::cs,?_,?_,by simp [extra,outs],?_⟩
  · exact WordRefinement.collects P oldval (WordRefinement.insert_zero _)
  · change old D g+weighted (cells D) (merge empty (sumCounts cs))=x
    rw [PierceMatrix.empty_merge,idx]
  · intro c hc
    rcases List.mem_cons.mp hc with h | h
    · subst c; exact Or.inr rfl
    · exact valid c h

theorem lifted_certificate (count) {x xs} (h : (liftedModel I count).value x xs) : Certificate I x xs := by
  change Generated (liftTrace I).map (matrixSeed P D) x xs at h
  induction h with
  | single x => exact certificate_single I x
  | given h => obtain ⟨e,rfl,h⟩ := h; exact certificate_old I h
  | sum cols _ _ ih jh => exact certificate_sum I cols ih jh
  | collect gs ne perm _ ih => exact certificate_collect I ih ⟨gs,ne,perm,rfl⟩
  | duplicate _ ih => exact certificate_dup I ih

end FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

open MatrixRefinement (Matrix Balanced weighted)
open PierceMatrix (Grid Margins old cells Extension merge empty stripes)
open DoubleTrace (Germ)
open DecompositionProfiles (total)
open InitialSubmodel (w)

private local instance : Std.Associative (α := Grid) (·+·) := ⟨MonoidLaws.add_assoc⟩
private local instance : Std.Commutative (α := Grid) (·+·) := ⟨MonoidLaws.add_comm⟩

theorem stripe_total {α : Type} (f : α → Grid) (xs : List α) :
    stripes (total (xs.map f))=total (xs.map (fun z => stripes (f z))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (PierceMatrix.stripes_merge _ _).trans (congrArg (merge _) ih)

private theorem stripe_exists {r : Grid} (h : Balanced r) : ∃ p, r=stripes p := by
  obtain ⟨a,b,c,d,_,he⟩ := MatrixRefinement.balanced_decomposition r h
  exact ⟨⟨a,b,c,d⟩,he⟩

private noncomputable def part (c : Column) : Grid := by
  classical
  exact if h : c.out≠w ∧ Balanced c.counts then (stripe_exists h.2).choose else empty

private noncomputable def remainder (c : Column) : Grid := by
  classical
  exact if c.out=w then c.counts else empty

private theorem count_parts {c : Column} (h : c.out≠w → Balanced c.counts) :
    merge (remainder c) (stripes (part c))=c.counts := by
  classical
  by_cases hf : c.out=w
  · simp [remainder,part,hf]
  · have hc := h hf
    have both : c.out≠w ∧ Balanced c.counts := ⟨hf,hc⟩
    simp only [remainder,hf,if_false,part,dif_pos both,PierceMatrix.empty_merge]
    exact (stripe_exists hc).choose_spec.symm

private theorem plan_sum (cs : List Column) (h : ∀ c∈cs, c.out≠w → Balanced c.counts) :
    merge (total (cs.map remainder)) (stripes (total (cs.map part)))=sumCounts cs := by
  rw [stripe_total]
  change total (cs.map remainder)+total (cs.map (fun z => stripes (part z)))=_
  rw [← total_pair]
  exact congrArg total (List.map_congr_left (fun c hc => count_parts (h c hc)))

private theorem add_extra (l r : List Column) (c : Column) (extra : Grid) :
    let plan := l.map (fun x => (x,part x)) ++ (c,merge (part c) extra)::r.map (fun x => (x,part x))
    (total (plan.map Prod.snd))=merge (total ((l++c::r).map part)) extra := by
  simp only [List.map_append,List.map_cons,List.map_map,Function.comp_def,total_append',total]
  change total (l.map part) + ((part c+extra) + total (r.map part)) =
    (total (l.map part) + (part c+total (r.map part))) + extra
  ac_rfl

/-- Finite slots have their own row-column decomposition. The left-over
mass on all full slots is balanced as a whole and can be placed in any
one of those slots. -/
theorem allocate (cs : List Column) (h : ∀ c∈cs, c.out≠w → Balanced c.counts)
    (balanced : Balanced (sumCounts cs)) :
    ∃ plan : List (Column × Grid), plan.map Prod.fst=cs ∧
      stripes (total (plan.map Prod.snd))=sumCounts cs ∧
      ∀ z∈plan, z.1.out≠w → stripes z.2=z.1.counts := by
  classical
  have split := plan_sum cs h
  have hr : Balanced (total (cs.map remainder)) :=
    (PierceMatrix.merge_stripes_balanced _ _).mp (split ▸ balanced)
  have finite {c} (hc : c∈cs) (hn : c.out≠w) : stripes (part c)=c.counts := by
    simpa only [remainder,hn,if_false,PierceMatrix.empty_merge] using count_parts (h c hc)
  by_cases has : ∃ c∈cs, c.out=w
  · obtain ⟨c,hc,full⟩ := has
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hc
    obtain ⟨extra,ex⟩ := stripe_exists hr
    let plan := l.map (fun x => (x,part x)) ++ (c,merge (part c) extra)::r.map (fun x => (x,part x))
    refine ⟨plan,?_,?_,?_⟩
    · simp [plan,List.map_map,Function.comp_def]
    · rw [add_extra l r c extra,PierceMatrix.stripes_merge,← ex,PierceMatrix.merge_comm,split]
    · intro z hz hn
      rcases List.mem_append.mp hz with zl | zr
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp zl
        exact finite (by simp [hp]) hn
      · rcases List.mem_cons.mp zr with eq | hr'
        · exact False.elim (hn (eq ▸ full))
        · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr'
          exact finite (by simp [hp]) hn
  · have remzero : total (cs.map remainder)=empty := by
      have hh (c) (hc : c∈cs) : remainder c=empty := if_neg (fun he => has ⟨c,hc,he⟩)
      clear h balanced split hr finite has
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        change merge (remainder c) (total (cs.map remainder))=empty
        rw [hh c (by simp),PierceMatrix.empty_merge,ih (fun v hv => hh v (by simp [hv]))]
    refine ⟨cs.map (fun x => (x,part x)),by simp [List.map_map,Function.comp_def],?_,?_⟩
    · simpa only [List.map_map,Function.comp_def,remzero,PierceMatrix.empty_merge] using split
    · intro z hz hn
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
      exact finite hc hn

end FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.WordRefinement

open DoubleTrace (Germ)
open DecompositionProfiles (total)
open InitialSubmodel (w)

variable {M : Type} [Add M] [Zero M] (P : Submodel M)

private theorem rearrange {e u v} (h : P.value e u) (p : v.Perm u) : P.value e v :=
  collects P h (collect_perm (P.nonempty_words h) p)

private theorem inflate {e t tail} (h : P.value e (w::t::tail)) : P.value e (w::w::tail) := by
  have absorb : t+w=w := by
    induction t using Quotient.inductionOn with
    | _ x => exact (DoubleTrace.germ_add _ _).symm.trans (congrArg _ (DoubleTrace.plus_full x))
  let op : Collect [w,w,t] [w,w] :=
    ⟨[[w],[w,t]],by simp,by simp,by simp [total,MonoidLaws.add_zero,MonoidLaws.add_comm w t,absorb]⟩
  exact collects P (P.closed.duplicate h) (collect_append op tail)

private theorem inflate_tail {e} (cs : List (Germ × Germ)) (pre : Word)
    (ok : ∀ p ∈ cs, p.1=p.2 ∨ p.2=w)
    (h : P.value e (w::(pre++cs.map Prod.fst))) : P.value e (w::(pre++cs.map Prod.snd)) := by
  induction cs generalizing pre with
  | nil => exact h
  | cons p ps ih =>
    have entry := ok p (by simp)
    have h₀ : P.value e (w::p.1::(pre++ps.map Prod.fst)) :=
      rearrange P h (List.perm_middle.symm.cons _)
    have h₁ : P.value e (w::p.2::(pre++ps.map Prod.fst)) := by
      rcases entry with eq | eq
      · rw [←eq]; exact h₀
      · rw [eq]; exact inflate P h₀
    have h₂ : P.value e (w::(pre++p.2::ps.map Prod.fst)) :=
      rearrange P h₁ (List.perm_middle.cons _)
    simpa [List.append_assoc] using ih (pre++[p.2]) (fun q hq => ok q (by simp [hq]))
      (by simpa [List.append_assoc] using h₂)

/-- A surviving full entry can be duplicated into any designated slots.
    Collection merges each replaced source entry into its new full copy. -/
theorem restore_full {e} (cs : List (Germ × Germ))
    (survives : (w,w) ∈ cs) (changes : ∀ p ∈ cs, p.1=p.2 ∨ p.2=w)
    (allowed : P.value e (cs.map Prod.fst)) : P.value e (cs.map Prod.snd) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp survives
  have perm : (l++(w,w)::r).Perm ((w,w)::(l++r)) := List.perm_middle
  have old := rearrange P allowed (perm.symm.map Prod.fst)
  have next := inflate_tail P (e:=e) (l++r) [] (fun p hp =>
    changes p (perm.mem_iff.mpr (List.mem_cons_of_mem _ hp))) old
  exact rearrange P next (perm.map Prod.snd)

end FaithfulBorel.RigidKetonen.PierceSubmodels.WordRefinement

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

open MatrixRefinement (Matrix Balanced weighted)
open PierceMatrix (Grid Margins old cells Extension merge empty stripes)
open DoubleTrace (Germ)
open DecompositionProfiles (total)
open InitialSubmodel (w)

variable {M : Type} [Add M] [Zero M] [MonoidLaws M] {P : Submodel M} {D : Margins M}

omit [MonoidLaws M] in
private theorem trace_padded (x : M) (n : Nat) :
    P.value x (P.trace.map x :: List.replicate n 0) := by
  let gs : List Word := [P.trace.map x] :: List.replicate n []
  have q := P.closed.collect (P.closed.single x) gs (by simp [gs]) (by simp [gs])
  simpa [gs,List.map_replicate,total,MonoidLaws.add_zero] using q

/-- Separate singletons may be put into separate columns of one old word. -/
theorem trace_word (xs : List M) (nonempty : xs≠[]) : P.value (total xs) (xs.map P.trace.map) := by
  have const {α : Type} (vs : List α) : vs.map (fun _ => (0:Germ))=List.replicate vs.length 0 := by
    induction vs <;> simp_all [List.replicate_succ]
  induction xs with
  | nil => exact False.elim (nonempty rfl)
  | cons x xs ih =>
    cases xs with
    | nil => simpa [total,MonoidLaws.add_zero] using P.closed.single x
    | cons y ys =>
      let tail := y::ys
      let cols := (P.trace.map x,0) :: tail.map (fun v => (0,P.trace.map v))
      let hs := ih (by simp)
      have hr := WordRefinement.collects P hs (WordRefinement.insert_zero _)
      refine P.closed.subadd ⟨cols,?_,?_,?_⟩
      · simpa [cols,tail,List.map_map,Function.comp_def,const,List.replicate_succ] using trace_padded (P:=P) x tail.length
      · simpa [cols,tail,List.map_map,Function.comp_def] using hr
      · simp [cols,tail,List.map_map,Function.comp_def,MonoidLaws.add_zero,MonoidLaws.zero_add]

theorem weighted_total {α : Type} (g : Matrix M) (f : α → Grid) (xs : List α) :
    weighted g (total (xs.map f)) = total (xs.map (fun x => weighted g (f x))) := by
  induction xs with
  | nil => exact PierceMatrix.weighted_empty _
  | cons a xs ih => exact (PierceMatrix.weighted_merge _ _ _).trans (congrArg (_+·) ih)

theorem trace_weight (I : IndependentAssignment P D) (p : Grid) :
    P.trace.map (weighted D.values p)=weighted I.assignment.cells (stripes p) := by
  rw [← lift_old I,PierceMatrix.transfer]
  exact I.assignment.lift_bare _

private theorem total_contains_full (xs : Word) (hw : w∈xs) : total xs=w := by
  induction xs with
  | nil => cases hw
  | cons x xs ih =>
    rcases List.mem_cons.mp hw with h | h
    · subst x; exact full_add _
    · change x+total xs=w; rw [ih h,add_full]

private theorem full_occurs (xs : Word) (valid : ∀ t∈xs, SplitWords.Good t) (full : total xs=w) : w∈xs := by
  induction xs with
  | nil => exact False.elim (InitialSubmodel.w_ne_zero full.symm)
  | cons x xs ih =>
    have v := fun t (ht : t∈xs) => valid t (by simp [ht])
    rcases SplitWords.full_prime (valid x (by simp)) (SplitWords.good_total xs v) full with h | h
    · exact List.mem_cons.mpr (Or.inl h.symm)
    · exact List.mem_cons_of_mem _ (ih v h)

omit [MonoidLaws M] in
/-- If an old word and a proposed word have the same full trace and agree
at each finite target position, duplication realizes the proposed word. -/
private theorem recover_full (valid : IndependentSplit.Genuine P) {e}
    (cs : List (Germ × Germ)) (ok : ∀ z∈cs, z.1=z.2 ∨ z.2=w)
    (allowed : P.value e (cs.map Prod.fst)) (trace : total (cs.map Prod.snd)=P.trace.map e) :
    P.value e (cs.map Prod.snd) := by
  classical
  by_cases has : w∈cs.map Prod.snd
  · have full := (P.common allowed).trans (trace.symm.trans (total_contains_full _ has))
    obtain ⟨p,hp,pw⟩ := List.mem_map.mp (full_occurs _ (fun t ht => valid _ ⟨e,_,allowed,ht⟩) full)
    have tgt : p.2=w := (ok p hp).elim (fun he => he.symm.trans pw) id
    have pair : p=(w,w) := Prod.ext pw tgt
    exact WordRefinement.restore_full P cs (pair ▸ hp) ok allowed
  · have eq : cs.map Prod.fst=cs.map Prod.snd := List.map_congr_left fun z hz =>
      (ok z hz).resolve_right (fun he => has (List.mem_map.mpr ⟨z,hz,he⟩))
    exact eq ▸ allowed

/-- Section 2.18.1(b). The matrix extension reflects all words over the
old coordinate domain at every old element, including words with
several full entries. -/
theorem old_words (I : IndependentAssignment P D) (count : CountableIndex M)
    (valid : IndependentSplit.Genuine P) {e xs} (dom : ∀ t∈xs, P.Domain t)
    (h : (liftedModel I count).value (old D e) xs) : P.value e xs := by
  classical
  obtain ⟨g,cs,hg,idx,rfl,vc⟩ := lifted_certificate I count h
  obtain ⟨p,hp,ge⟩ := PierceMatrix.recover_margins D g e (sumCounts cs) idx
  have bal : Balanced (sumCounts cs) := hp ▸ MatrixRefinement.balanced_rowsCols p.a p.b p.c p.d
  have finite (c) (hc : c∈cs) (hn : c.out≠w) : Balanced c.counts :=
    I.balanced ⟨g,_,hg,List.mem_map.mpr ⟨c,hc,rfl⟩⟩ (dom _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
      hn _ ((vc c hc).resolve_right hn)
  obtain ⟨plan,projects,totals,atFinite⟩ := allocate cs finite bal
  let val := fun z : Column × Grid => weighted D.values z.2
  let src := fun z : Column × Grid => z.1.base+P.trace.map (val z)
  let target := fun z : Column × Grid => z.1.out
  let compare := plan.map (fun z => (src z,target z))
  have en : e=g+total (plan.map val) := by
    rw [ge,← weighted_total D.values Prod.snd plan]
    exact congrArg (g+·) (PierceMatrix.weight_unique D (hp.symm.trans totals.symm))
  have project (f : Column → Germ) : plan.map (fun z => f z.1)=cs.map f := by
    rw [← projects]; simp
  have outs : compare.map Prod.snd=cs.map Column.out := by
    simpa only [compare,target,List.map_map,Function.comp_def] using project Column.out
  rw [← outs]
  apply recover_full valid compare
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    by_cases hn : z.1.out=w
    · exact Or.inr hn
    · left
      change z.1.base+P.trace.map (weighted D.values z.2)=z.1.out
      rw [trace_weight I,atFinite z hz hn]
      exact (vc _ (projects ▸ List.mem_map.mpr ⟨z,hz,rfl⟩)).resolve_right hn
  · let cols := plan.map (fun z => (z.1.base,P.trace.map (val z)))
    have noempty : plan≠[] := by
      rintro rfl
      exact P.nonempty_words hg (by rw [← projects]; rfl)
    rw [en]
    refine P.closed.subadd ⟨cols,?_,?_,?_⟩
    · simpa only [cols,List.map_map,Function.comp_def,project Column.base] using hg
    · simpa only [cols,List.map_map,Function.comp_def] using trace_word (P:=P) (plan.map val) (by simpa using noempty)
    · simp [compare,cols,src,List.map_map,Function.comp_def]
  · rw [outs]
    exact ((liftedModel I count).common h).trans (lift_old I e)

end FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

open MatrixRefinement (Matrix)
open PierceMatrix (Margins)
open IndependentSplit (Genuine)

structure RefinementResult (U : CountableMonoid) (P : Submodel U.Carrier)
    (a b c d : U.Carrier) where
  space : CountableMonoid
  incl : PureEmbedding U.Carrier space.Carrier
  model : Submodel space.Carrier
  genuine : Genuine model
  generated : SpecialGenerated space.Carrier
  agree : ∀ e xs, (∀ t∈xs, P.Domain t) → (model.value (incl.toFun e) xs ↔ P.value e xs)
  trace_old : ∀ e, model.trace.map (incl.toFun e)=P.trace.map e
  entries : Matrix space.Carrier
  margins : incl.toFun a=entries.a+entries.b ∧ incl.toFun b=entries.c+entries.d ∧
    incl.toFun c=entries.a+entries.c ∧ incl.toFun d=entries.b+entries.d

/-- The local matrix refinement in Lemma 2.18.1(b), including degenerate
equations. The positive case uses the pure quotient generated by four
nonzero special cells and the independent trace assignment. -/
noncomputable def refine_one (U : CountableMonoid) (P : Submodel U.Carrier)
    (sp : SpecialGenerated U.Carrier) (valid : Genuine P) (a b c d : U.Carrier)
    (eq : a+b=c+d) : RefinementResult U P a b c d := by
  let trivial (v : Matrix U.Carrier)
      (hm : a=v.a+v.b ∧ b=v.c+v.d ∧ c=v.a+v.c ∧ d=v.b+v.d) :
      RefinementResult U P a b c d :=
    ⟨U,PureEmbedding.id _,P,valid,sp,fun _ _ _ => Iff.rfl,fun _ => rfl,v,hm⟩
  by_cases ha : a=0
  · subst a
    exact trivial ⟨0,0,c,d⟩ (by simp_all [MonoidLaws.add_zero,MonoidLaws.zero_add])
  by_cases hb : b=0
  · subst b
    exact trivial ⟨c,d,0,0⟩ (by simp_all [MonoidLaws.add_zero,MonoidLaws.zero_add])
  by_cases hc : c=0
  · subst c
    exact trivial ⟨0,a,0,b⟩ (by simp_all [MonoidLaws.add_zero,MonoidLaws.zero_add])
  by_cases hd : d=0
  · subst d
    exact trivial ⟨a,0,b,0⟩ (by simp_all [MonoidLaws.add_zero,MonoidLaws.zero_add])
  let D : Margins U.Carrier := ⟨⟨a,b,c,d⟩,eq,ha,hb,hc,hd⟩
  let I := independent_assignment P U.countable valid D
  let V : CountableMonoid := { Carrier := PierceMatrix.Extension D, countable := PierceMatrix.countable D U.countable }
  exact {
    space := V
    incl := PierceMatrix.embedding D
    model := liftedModel I U.countable
    genuine := lifted_genuine I U.countable valid
    generated := PierceMatrix.special_generated D sp
    agree := fun _ _ dom => ⟨old_words I U.countable valid dom,lifted_contains I U.countable⟩
    trace_old := lift_old I
    entries := PierceMatrix.cells D
    margins := PierceMatrix.margins D }

end FaithfulBorel.RigidKetonen.PierceSubmodels.MatrixTrace

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.StageUnion

/-- Pierce's elementary matrix construction followed by the same-carrier
    separation expansion, with the four refining cells retained. -/
theorem matrixStep : MatrixStep := by
  intro A a b c d eq
  let T := MatrixTrace.refine_one A.space A.model A.special A.good a b c d eq
  obtain ⟨Q,expand,good,_,sep,_⟩ := IndependentSplit.separating_expansion T.model T.space.countable T.genuine
  let B : Stage := ⟨T.space,Q,good,T.generated,sep⟩
  let f : Map A B := ⟨T.incl,fun e xs dom => by
    have hd : ∀ t ∈ xs, T.model.Domain t := by
      intro t ht
      obtain ⟨g,w,ok,hm⟩ := dom t ht
      exact ⟨_,w,(T.agree g w (fun u hu => ⟨g,w,ok,hu⟩)).mpr ok,hm⟩
    exact (expand _ _ hd).trans (T.agree e xs dom)⟩
  exact ⟨B,f,_,_,_,_,T.margins⟩

private theorem seed_genuine (S : CountableMonoid) : IndependentSplit.Genuine (initial S.Carrier) := by
  rintro t ⟨e,word,h,ht⟩
  rcases h.2.1 t ht with rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨⟨.full,Or.inr (Or.inl ⟨rfl,0,fun _ _ => rfl⟩)⟩,rfl⟩

/-- The manuscript's version of Pierce's Basic Lemma 2.20, beginning
    with the duplicated-full-trace seed. The resulting countable pure
    extension realizes all words and refines every binary sum equation. -/
theorem saturated_seed (S : CountableMonoid) (gen : SpecialGenerated S.Carrier) : Nonempty (Saturated S) := by
  obtain ⟨P,exp,good,_,sep,_⟩ := IndependentSplit.separating_expansion (initial S.Carrier) S.countable (seed_genuine S)
  let A : Stage := ⟨S,P,good,gen,sep⟩
  obtain ⟨B,f,mat,split⟩ := saturate matrixStep A
  exact ⟨{
    space := B.space
    base := f.incl
    model := B.model
    gen := B.special
    matrix := mat
    separates := B.separates
    realizes := split
    genuine := B.good
    origin := fun e he => (f.trace e).trans ((exp.trace_eq e).trans (InitialSubmodel.trace_positive he)) }⟩

end FaithfulBorel.RigidKetonen.PierceSubmodels.StageUnion

/-! ## The Cantor kernel

The points are infinite bit sequences. A clopen is determined by finitely
many initial bits. Compactness follows by choosing a branch of cylinders
that have no finite subcover, and countability by coding finite truth tables.
-/
namespace FaithfulBorel.RigidKetonen.PierceStone.Cantor

abbrev Point := Nat → Bool
def Agree (n : Nat) (x y : Point) := ∀ i, i<n → x i=y i
def Determines (n : Nat) (u : Region Point) := ∀ x y, Agree n x y → (u x ↔ u y)
def Clopen (u : Region Point) := ∃ n, Determines n u

private def bit (x : Point) (n : Nat) (v : Bool) : Point := fun i => if i=n then v else x i
private theorem earlier (p : Point) (n) (v) : Agree n p (bit p n v) :=
  fun i hi => by simp [bit,Nat.ne_of_lt hi]

private theorem next_agree {n} {p x : Point} (g : Agree n p x) :
    Agree (n+1) (bit p n (x n)) x := by
  intro i hi
  by_cases e : i=n
  · simp [bit,e]
  · simpa [bit,e] using g i (by omega)

private theorem compact (F : Region Point → Prop) (cl : ∀ u, F u → Clopen u)
    (cover : ∀ p, ∃ u, F u ∧ u p) :
    ∃ us : List (Region Point), (∀ u ∈ us,F u) ∧ ∀ x, joinRegions us x := by
  classical
  let finite (n : Nat) (x : Point) := ∃ us : List (Region Point),
    (∀ u ∈ us,F u) ∧ ∀ y, Agree n x y → joinRegions us y
  let root : Point := fun _ => false
  by_cases yes : finite 0 root
  · obtain ⟨us,h,c⟩ := yes
    exact ⟨us,h,fun y => c y (fun _ h => False.elim (Nat.not_lt_zero _ h))⟩
  have step {n x} (bad : ¬finite n x) : ∃ b, ¬finite (n+1) (bit x n b) := by
    by_cases left : finite (n+1) (bit x n false)
    · refine ⟨true,fun right => bad ?_⟩
      obtain ⟨l,lh,lc⟩ := left
      obtain ⟨r,rh,rc⟩ := right
      refine ⟨l++r,fun u hu => (List.mem_append.mp hu).elim (lh u) (rh u),fun y h => ?_⟩
      have extn := next_agree h
      cases b : y n with
      | false =>
        rw [b] at extn
        obtain ⟨u,hu,uy⟩ := lc y extn
        exact ⟨u,List.mem_append_left _ hu,uy⟩
      | true =>
        rw [b] at extn
        obtain ⟨u,hu,uy⟩ := rc y extn
        exact ⟨u,List.mem_append_right _ hu,uy⟩
    · exact ⟨false,left⟩
  let path : (n : Nat) → {x : Point // ¬finite n x} := fun n =>
    Nat.rec (motive := fun k => {x : Point // ¬finite k x}) ⟨root,yes⟩
      (fun k old => ⟨bit old.val k (step old.property).choose,(step old.property).choose_spec⟩) n
  have next (n) : Agree n (path n).val (path (n+1)).val := earlier _ _ _
  have later {n m} (le : n≤m) : Agree n (path n).val (path m).val := by
    induction le with
    | refl => exact fun _ _ => rfl
    | @step k h ih => exact fun i hi => (ih i hi).trans (next k i (Nat.lt_of_lt_of_le hi h))
  let z : Point := fun i => (path (i+1)).val i
  have branch (n) : Agree n (path n).val z :=
    fun i hi => (later (show i+1≤n by omega) i (by omega)).symm
  obtain ⟨u,fu,uz⟩ := cover z
  obtain ⟨n,depends⟩ := cl u fu
  exact False.elim ((path n).property ⟨[u],fun v hv => List.mem_singleton.mp hv ▸ fu,
    fun y h => ⟨u,by simp,(depends z y (fun i hi => ((branch n i hi).symm.trans (h i hi)))).mp uz⟩⟩)

def space : Space where
  Point := Point
  clopen := Clopen
  whole := ⟨0,fun _ _ _ => Iff.rfl⟩
  compl_clopen := fun ⟨n,h⟩ => ⟨n,fun x y g => not_congr (h x y g)⟩
  inter_clopen := fun ⟨n,h⟩ ⟨m,k⟩ => ⟨max n m,fun x y g =>
    and_congr (h x y (fun i hi => g i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))))
      (k x y (fun i hi => g i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))))⟩
  separates := by
    intro x y ne
    have dif : ∃ i, x i≠y i := Classical.byContradiction (fun h => ne (funext
      (fun i => Classical.byContradiction (fun e => h ⟨i,e⟩))))
    obtain ⟨i,h⟩ := dif
    exact ⟨fun p => x i=p i,⟨i+1,fun p q eql => Iff.of_eq (congrArg (x i=·) (eql i (by omega)))⟩,rfl,h⟩
  compact := compact

theorem perfect : Attach.NoIsolated space := by
  intro x u ⟨n,h⟩ ux
  let y := bit x n (!(x n))
  have ne : y ≠ x := by
    intro e
    have z := congrFun e n
    change bit x n (!(x n)) n=x n at z
    cases q : x n <;> simp [bit,q] at z
  exact ⟨y,ne,(h x y (earlier x n _)).mp ux⟩

private def samples : Nat → List Point
  | 0 => [fun _ => false]
  | n+1 => (samples n).flatMap (fun p => [bit p n false,bit p n true])

private theorem sample (n) (x : Point) : ∃ p ∈ samples n, Agree n p x := by
  induction n with
  | zero => exact ⟨fun _ => false,by simp [samples],fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨p,hp,h⟩ := ih
    exact ⟨bit p n (x n),List.mem_flatMap.mpr ⟨p,hp,by cases x n <;> simp⟩,next_agree h⟩

private def wordCode : List Bool → Nat
  | [] => 0
  | b::bs => SpecialSplit.pairCode (if b then 1 else 0) (wordCode bs)+1

private theorem word_inj {a b} (e : wordCode a=wordCode b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [wordCode]
  | cons v vs ih =>
    cases b with
    | nil => simp [wordCode] at e
    | cons w ws =>
      obtain ⟨h,k⟩ := SpecialSplit.pairCode_injective (Nat.succ.inj e)
      have same : v=w := by cases v <;> cases w <;> simp_all
      rw [same,ih k]

private theorem lookup {I : Type} (is : List I) {f g : I → Bool} (h : is.map f=is.map g) :
    ∀ i ∈ is, f i=g i := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨e,k⟩ := List.cons.inj h
    exact fun j hj => (List.mem_cons.mp hj).elim (fun eq => eq.symm ▸ e) (ih k j)

theorem countable : CountableIndex (Attach.Clopens space) := by
  classical
  let len (u : Attach.Clopens space) := u.property.choose
  let bits (u : Attach.Clopens space) (n) := (samples n).map (fun x => decide (u.val x))
  let code (u : Attach.Clopens space) := SpecialSplit.pairCode (len u) (wordCode (bits u (len u)))
  have inj {u v : Attach.Clopens space} (e : code u=code v) : u=v := by
    obtain ⟨hn,hb⟩ := SpecialSplit.pairCode_injective e
    have eqv : bits u (len u)=bits v (len u) :=
      (word_inj hb).trans (congrArg (bits v) hn.symm)
    apply Subtype.ext
    funext x
    obtain ⟨p,hp,agree⟩ := sample (len u) x
    have vals := lookup (samples (len u)) eqv p hp
    have truth : u.val p ↔ v.val p := by simpa using vals
    have agree' : Agree (len v) p x := hn ▸ agree
    exact propext (((u.property.choose_spec p x agree).symm.trans truth).trans
      (v.property.choose_spec p x agree'))
  let read (n : Nat) : Attach.Clopens space := if h : ∃ u,code u=n then h.choose else ⟨_,space.whole⟩
  refine ⟨read,fun u => ⟨code u,?_⟩⟩
  have yes : ∃ v,code v=code u := ⟨u,rfl⟩
  simp only [read,dif_pos yes]
  exact inj yes.choose_spec

end FaithfulBorel.RigidKetonen.PierceStone.Cantor

namespace FaithfulBorel.RigidKetonen.PierceStone.MeasureTree

open Vaught (Partition)
variable {C : Chart} {M : Type} [Add M] [Zero M] [MonoidLaws M]

abbrev Void (a : C.Piece) := ∀ x, ¬a.region x
abbrev Valid (a : C.Piece) (m : M) := m=0 ↔ Void a
abbrev Disjoint (a b : C.Piece) := ∀ x, a.region x → ¬b.region x
def AtomlessChart (C : Chart) := ∀ a : C.Piece, (∃ x, a.region x) → ∃ l r,
  Partition a l r ∧ (∃ x, l.region x) ∧ ∃ x, r.region x
def AtomlessMonoid (M : Type) [Add M] [Zero M] := ∀ m : M, m ≠ 0 →
  ∃ v w, v≠0 ∧ w≠0 ∧ v+w=m

inductive Tree (C : Chart) (M : Type) [Add M] [Zero M] : C.Piece → M → Type where
  | atom {a m} : Valid a m → Tree C M a m
  | fork {a l r m v w} : Partition a l r → v+w=m → Tree C M l v → Tree C M r w → Tree C M a m

namespace Tree
variable {a : C.Piece} {m : M}

def Decides {a : C.Piece} {m : M} (t : Tree C M a m) (u : C.Piece) : Prop :=
  match t with
  | @atom _ _ _ _ b _ _ => inside b.region u.region ∨ Disjoint b u
  | fork _ _ l r => l.Decides u ∧ r.Decides u

noncomputable def mass {a : C.Piece} {m : M} (t : Tree C M a m) (u : C.Piece) : M := by
  classical
  exact match t with
  | @atom _ _ _ _ b k _ => if inside b.region u.region then k else 0
  | fork _ _ l r => l.mass u+r.mass u

omit [MonoidLaws M] in
theorem entire (t : Tree C M a m) {u : C.Piece} (sub : inside a.region u.region) :
    t.Decides u ∧ t.mass u=m := by
  induction t with
  | atom h => exact ⟨.inl sub,by simp [mass,sub]⟩
  | fork p eq l r ih jh =>
    obtain ⟨d,e⟩ := ih (fun x h => sub x (p.left_sub x h))
    obtain ⟨f,g⟩ := jh (fun x h => sub x (p.right_sub x h))
    exact ⟨⟨d,f⟩,by simp only [mass,e,g,eq]⟩

theorem outside (t : Tree C M a m) {u : C.Piece} (dis : Disjoint a u) :
    t.Decides u ∧ t.mass u=0 := by
  induction t with
  | @atom a m h =>
    refine ⟨.inr dis,?_⟩
    by_cases s : inside a.region u.region
    · simp only [mass,if_pos s]
      exact h.mpr (fun x ax => dis x ax (s x ax))
    · simp [mass,s]
  | fork p _ _ _ ih jh =>
    obtain ⟨d,e⟩ := ih (fun x h => dis x (p.left_sub x h))
    obtain ⟨f,g⟩ := jh (fun x h => dis x (p.right_sub x h))
    exact ⟨⟨d,f⟩,by simp only [mass,e,g,MonoidLaws.add_zero]⟩

def Preserves (t s : Tree C M a m) := ∀ u, t.Decides u → s.Decides u ∧ s.mass u=t.mass u

theorem atom_preserved (h : Valid a m) (s : Tree C M a m) : (atom h).Preserves s := by
  intro u d
  rcases d with sub|off
  · exact ⟨(s.entire sub).1,(s.entire sub).2.trans ((atom h).entire sub).2.symm⟩
  · exact ⟨(s.outside off).1,(s.outside off).2.trans ((atom h).outside off).2.symm⟩

omit [MonoidLaws M] in
theorem fork_preserved {a l r : C.Piece} {m v w : M} (p : Partition a l r) (eq : v+w=m)
    {l₀ l₁ : Tree C M l v} {r₀ r₁ : Tree C M r w} (f : l₀.Preserves l₁) (g : r₀.Preserves r₁) :
    (fork p eq l₀ r₀).Preserves (fork p eq l₁ r₁) := by
  intro u h
  obtain ⟨d,e⟩ := f u h.1
  obtain ⟨j,k⟩ := g u h.2
  exact ⟨⟨d,j⟩,by simp only [mass,e,k]⟩

omit [MonoidLaws M] in
theorem local_congr (t : Tree C M a m) {u v : C.Piece} (huv : ∀ x, a.region x → (u.region x ↔ v.region x)) :
    (t.Decides u ↔ t.Decides v) ∧ t.mass u=t.mass v := by
  induction t with
  | @atom a m h =>
    have sub : inside a.region u.region ↔ inside a.region v.region := ⟨
      fun h x ax => (huv x ax).mp (h x ax),fun h x ax => (huv x ax).mpr (h x ax)⟩
    have off : Disjoint a u ↔ Disjoint a v := ⟨
      fun h x ax vx => h x ax ((huv x ax).mpr vx),fun h x ax ux => h x ax ((huv x ax).mp ux)⟩
    refine ⟨or_congr sub off,?_⟩
    by_cases s : inside a.region u.region
    · simp [mass,s,sub.mp s]
    · have f : ¬inside a.region v.region := fun t => s (sub.mpr t)
      simp [mass,s,f]
  | fork p eq _ _ ih jh =>
    obtain ⟨d,e⟩ := ih (fun x h => huv x (p.left_sub x h))
    obtain ⟨f,g⟩ := jh (fun x h => huv x (p.right_sub x h))
    exact ⟨and_congr d f,by simp only [mass,e,g]⟩

theorem zero_test (t : Tree C M a m) {u : C.Piece} (du : t.Decides u) :
    t.mass u=0 ↔ Disjoint a u := by
  constructor
  · intro zero
    induction t with
    | @atom a m h =>
      rcases du with sub|off
      · have hm := h.mp (((atom h).entire sub).2.symm.trans zero)
        exact fun x ax => (hm x ax).elim
      · exact off
    | fork p _ _ _ ih jh =>
      obtain ⟨zl,zr⟩ := MonoidLaws.conical _ _ zero
      intro x ax ux
      exact ((p.cover x).mp ax).elim (fun l => ih du.1 zl x l ux) (fun r => jh du.2 zr x r ux)
  · exact fun off => (t.outside off).2

theorem additivity (t : Tree C M a m) {u v w : C.Piece} (P : Partition u v w)
    (du : t.Decides u) (dv : t.Decides v) (dw : t.Decides w) :
    t.mass v+t.mass w=t.mass u := by
  induction t with
  | @atom a m h =>
    let t := atom h
    by_cases used : ∃ x, a.region x ∧ u.region x
    · obtain ⟨x,ax,ux⟩ := used
      have allU := du.resolve_right (fun dis => dis x ax ux)
      rcases (P.cover x).mp ux with vx|wx
      · have sub := dv.resolve_right (fun dis => dis x ax vx)
        have disj : Disjoint a w := fun z az => P.disjoint z (sub z az)
        rw [(t.entire sub).2,(t.outside disj).2,(t.entire allU).2,MonoidLaws.add_zero]
      · have sub := dw.resolve_right (fun dis => dis x ax wx)
        have disj : Disjoint a v := fun z az vz => P.disjoint z vz (sub z az)
        rw [(t.outside disj).2,(t.entire sub).2,(t.entire allU).2,MonoidLaws.zero_add]
    · have dis : Disjoint a u := fun x ax ux => used ⟨x,ax,ux⟩
      rw [(t.outside (u:=v) (fun x ax vx => dis x ax (P.left_sub x vx))).2,
        (t.outside (u:=w) (fun x ax wx => dis x ax (P.right_sub x wx))).2,
        (t.outside dis).2,MonoidLaws.zero_add]
  | fork _ _ p q ih jh =>
    change (p.mass v+q.mass v)+(p.mass w+q.mass w)=p.mass u+q.mass u
    rw [← ih du.1 dv.1 dw.1,← jh du.2 dv.2 dw.2]
    letI : Std.Associative (α := M) (· + ·) := ⟨MonoidLaws.add_assoc⟩
    letI : Std.Commutative (α := M) (· + ·) := ⟨MonoidLaws.add_comm⟩
    ac_rfl

theorem decide_clopen (split : AtomlessMonoid M) (t : Tree C M a m) (u : C.Piece) :
    ∃ s : Tree C M a m, t.Preserves s ∧ s.Decides u := by
  induction t with
  | @atom a m valid =>
    by_cases all : inside a.region u.region
    · exact ⟨atom valid,atom_preserved valid _,.inl all⟩
    by_cases off : Disjoint a u
    · exact ⟨atom valid,atom_preserved valid _,.inr off⟩
    have nz : m≠0 := fun e => off (fun x ax => (valid.mp e x ax).elim)
    obtain ⟨v,w,nv,nw,eq⟩ := split m nz
    let l := C.meet a u
    let r := C.meet a (C.neg u)
    have p : Partition a l r := ⟨fun x => ⟨fun ax => by
      by_cases ux : u.region x
      · exact .inl ⟨ax,ux⟩
      · exact .inr ⟨ax,a.sub x ax,ux⟩, fun h => h.elim And.left And.left⟩,fun _ x y => y.2.2 x.2⟩
    have lv : Valid l v := iff_of_false nv (fun no => off (fun x ax ux => no x ⟨ax,ux⟩))
    have rw : Valid r w := iff_of_false nw (fun no => all (fun x ax => Classical.byContradiction
      (fun miss => no x ⟨ax,a.sub x ax,miss⟩)))
    exact ⟨fork p eq (atom lv) (atom rw),atom_preserved valid _,.inl (fun _ => And.right),
      .inr (fun _ hx => hx.2.2)⟩
  | fork p eq _ _ ih jh =>
    obtain ⟨s,sp,sd⟩ := ih
    obtain ⟨t,tp,td⟩ := jh
    exact ⟨fork p eq s t,fork_preserved p eq sp tp,sd,td⟩

end Tree
end FaithfulBorel.RigidKetonen.PierceStone.MeasureTree

namespace FaithfulBorel.RigidKetonen.PierceStone.MeasureTree.Tree

open Vaught (Partition)
variable {C : Chart} {M : Type} [Add M] [Zero M] [MonoidLaws M]

private theorem realize_atom (AC : AtomlessChart C) {a : C.Piece} {m v w : M}
    (ok : Valid a m) (eq : v+w=m) :
    ∃ l r, Partition a l r ∧ Valid l v ∧ Valid r w := by
  have zero : Valid C.empty (0:M) := ⟨fun _ _ => id,fun _ => rfl⟩
  by_cases vz : v=0
  · subst v
    rw [MonoidLaws.zero_add] at eq
    exact ⟨C.empty,a,⟨fun _ => ⟨Or.inr,fun h => h.elim False.elim id⟩,fun _ => False.elim⟩,zero,eq ▸ ok⟩
  by_cases wz : w=0
  · subst w
    rw [MonoidLaws.add_zero] at eq
    exact ⟨a,C.empty,⟨fun _ => ⟨Or.inl,fun h => h.elim id False.elim⟩,fun _ _ => id⟩,eq ▸ ok,zero⟩
  have live : ∃ x, a.region x := Classical.byContradiction (fun no =>
    vz (MonoidLaws.conical _ _ (eq.trans (ok.mpr (fun x ax => no ⟨x,ax⟩)))).1)
  obtain ⟨l,r,p,⟨x,hx⟩,⟨y,hy⟩⟩ := AC a live
  exact ⟨l,r,p,iff_of_false vz (fun h => h x hx),iff_of_false wz (fun h => h y hy)⟩

private theorem cutBoth {a l r : C.Piece} (p : Partition a l r) (u : C.Piece) :
    Partition (C.meet a u) (C.meet l u) (C.meet r u) where
  cover x := ⟨fun ⟨ax,ux⟩ => ((p.cover x).mp ax).elim (fun lx => .inl ⟨lx,ux⟩) (fun rx => .inr ⟨rx,ux⟩),
    fun h => h.elim (fun ⟨lx,ux⟩ => ⟨p.left_sub x lx,ux⟩) (fun ⟨rx,ux⟩ => ⟨p.right_sub x rx,ux⟩)⟩
  disjoint x hx hy := p.disjoint x hx.1 hy.1

omit [MonoidLaws M] in
private theorem join_decisions {a l r l' r' : C.Piece} {m v w : M}
    (P : Partition a l r) (e : v+w=m) (L : Tree C M l v) (R : Tree C M r w)
    (lc : inside l'.region l.region) (rc : inside r'.region r.region) (ld : L.Decides l') (rd : R.Decides r') :
    (fork P e L R).Decides (C.join l' r') ∧
      (fork P e L R).mass (C.join l' r') = L.mass l' + R.mass r' := by
  have hl := L.local_congr (u:=l') (v:=C.join l' r') (fun x lx => ⟨Or.inl,
    fun h => h.elim id (fun rx => (P.disjoint x lx (rc x rx)).elim)⟩)
  have hr := R.local_congr (u:=r') (v:=C.join l' r') (fun x rx => ⟨Or.inr,
    fun h => h.elim (fun lx => (P.disjoint x (lc x lx) rx).elim) id⟩)
  exact ⟨⟨hl.1.mp ld,hr.1.mp rd⟩,by simp only [mass,← hl.2,← hr.2]⟩

/-- A refinement of the leaf values can be realized by actual clopen cuts,
with every previously decided clopen retaining its value. -/
theorem refine_value (AC : AtomlessChart C) (refine : DecompositionProfiles.BinaryRefinement M)
    {a : C.Piece} {m : M} (t : Tree C M a m) (u : C.Piece) (du : t.Decides u)
    (v w : M) (eq : v+w=t.mass u) :
    ∃ (s : Tree C M a m) (l r : C.Piece), Partition (C.meet a u) l r ∧ t.Preserves s ∧
      s.Decides l ∧ s.mass l=v ∧ s.Decides r ∧ s.mass r=w := by
  induction t generalizing v w with
  | @atom a m valid =>
    rcases du with sub|off
    · have e := eq.trans ((atom valid).entire sub).2
      obtain ⟨l,r,P,lv,rw'⟩ := realize_atom AC valid e
      let L := atom lv
      let R := atom rw'
      let s := fork P e L R
      have meet : C.meet a u=a := Chart.Piece.ext (fun x => ⟨And.left,fun ax => ⟨ax,sub x ax⟩⟩)
      have ll := L.entire (u:=l) (fun _ => id)
      have rr := R.entire (u:=r) (fun _ => id)
      have lr := L.outside (u:=r) P.disjoint
      have rl := R.outside (u:=l) (fun x rx lx => P.disjoint x lx rx)
      refine ⟨s,l,r,by rw [meet]; exact P,atom_preserved valid _,⟨ll.1,rl.1⟩,?_,⟨lr.1,rr.1⟩,?_⟩
      · change L.mass l+R.mass l=v
        rw [ll.2,rl.2,MonoidLaws.add_zero]
      · change L.mass r+R.mass r=w
        rw [lr.2,rr.2,MonoidLaws.zero_add]
    · obtain ⟨vz,wz⟩ := MonoidLaws.conical _ _ (eq.trans ((atom valid).outside off).2)
      have em := (atom valid).outside (u:=C.empty) (fun _ _ => id)
      have p : Partition (C.meet a u) C.empty C.empty :=
        ⟨fun x => ⟨fun h => (off x h.1 h.2).elim,fun h => h.elim False.elim False.elim⟩,fun _ => False.elim⟩
      exact ⟨atom valid,_,_,p,atom_preserved valid _,em.1,em.2.trans vz.symm,em.1,em.2.trans wz.symm⟩
  | @fork a a0 a1 m m0 m1 P e A B ih jh =>
    obtain ⟨v0,w0,v1,w1,ae,be,ve,we⟩ := refine (A.mass u) (B.mass u) v w eq.symm
    obtain ⟨L,l0,r0,Q,lp,ld,le,rd,re⟩ := ih du.1 v0 w0 ae.symm
    obtain ⟨R,l1,r1,S,rp,lf,lg,rf,rg⟩ := jh du.2 v1 w1 be.symm
    have xl := join_decisions P e L R (fun x h => (Q.left_sub x h).1) (fun x h => (S.left_sub x h).1) ld lf
    have xr := join_decisions P e L R (fun x h => (Q.right_sub x h).1) (fun x h => (S.right_sub x h).1) rd rf
    exact ⟨fork P e L R,_,_,(cutBoth P u).columns Q S,fork_preserved P e lp rp,xl.1,
      xl.2.trans (by rw [le,lg,ve]),xr.1,xr.2.trans (by rw [re,rg,we])⟩

end FaithfulBorel.RigidKetonen.PierceStone.MeasureTree.Tree

namespace FaithfulBorel.RigidKetonen.PierceStone.MeasureTree

open Vaught (Partition)
variable {C : Chart} {M : Type} [Add M] [Zero M] [MonoidLaws M] {total : M}

private abbrev Request (C : Chart) (M : Type) := C.Piece × M × M

private def Met (s : Tree C M C.full total) (u : C.Piece) (v w : M) :=
  s.Decides u ∧ (v+w=s.mass u → ∃ l r, Partition u l r ∧
    s.Decides l ∧ s.mass l=v ∧ s.Decides r ∧ s.mass r=w)

private theorem step (AC : AtomlessChart C) (AM : AtomlessMonoid M)
    (refine : DecompositionProfiles.BinaryRefinement M) (t : Tree C M C.full total)
    (q : Request C M) : ∃ s, t.Preserves s ∧ Met s q.1 q.2.1 q.2.2 := by
  obtain ⟨u,v,w⟩ := q
  obtain ⟨s,p,d⟩ := t.decide_clopen AM u
  by_cases e : v+w=s.mass u
  · obtain ⟨f,l,r,P,fp,ld,le,rd,re⟩ := s.refine_value AC refine u d v w e
    have meet : C.meet C.full u=u := Chart.Piece.ext (fun x => ⟨And.right,fun ux => ⟨u.sub x ux,ux⟩⟩)
    rw [meet] at P
    exact ⟨f,fun x dx => ⟨(fp x (p x dx).1).1,(fp x (p x dx).1).2.trans (p x dx).2⟩,
      (fp u d).1,fun _ => ⟨l,r,P,ld,le,rd,re⟩⟩
  · exact ⟨s,p,d,fun h => (e h).elim⟩

private theorem countablePair {A B : Type} (h : CountableIndex A) (k : CountableIndex B) :
    CountableIndex (A × B) := by
  classical
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  let code (z : Nat × Nat) := SpecialSplit.pairCode z.1 z.2
  let read (n : Nat) := if e : ∃ p, code p = n then e.choose else (0,0)
  have back (p) : read (code p) = p := by
    have e : ∃ q, code q = code p := ⟨p,rfl⟩
    simp only [read,dif_pos e]
    obtain ⟨l,r⟩ := SpecialSplit.pairCode_injective e.choose_spec
    exact Prod.ext l r
  refine ⟨fun n => (f (read n).1,g (read n).2),fun p => ?_⟩
  obtain ⟨n,hn⟩ := hf p.1
  obtain ⟨m,hm⟩ := hg p.2
  exact ⟨code (n,m),(congrArg (fun z : Nat × Nat => (f z.1,g z.2)) (back (n,m))).trans (Prod.ext hn hm)⟩

/-- In a perfect Stone space a nonempty clopen splits into two nonempty
clopens. This also applies to every clopen support of the space. -/
theorem atomlessChart_of_noIsolated (C : Chart) (perfect : Attach.NoIsolated C.space) :
    AtomlessChart C := by
  intro a live
  obtain ⟨x,ax⟩ := live
  obtain ⟨y,ne,ay⟩ := perfect x a.region a.cl ax
  obtain ⟨u,cl,ux,uy⟩ := C.space.separates (Ne.symm ne)
  let l : C.Piece := ⟨inter a.region u,C.space.inter_clopen a.cl cl,fun z h => a.sub z h.1⟩
  let r : C.Piece := ⟨inter a.region (compl u),C.space.inter_clopen a.cl (C.space.compl_clopen cl),fun z h => a.sub z h.1⟩
  refine ⟨l,r,⟨fun z => ⟨fun az => ?_,fun h => h.elim And.left And.left⟩,fun _ h k => k.2 h.2⟩,
    ⟨x,ax,ux⟩,⟨y,ay,uy⟩⟩
  by_cases uz : u z
  · exact .inl ⟨az,uz⟩
  · exact .inr ⟨az,uz⟩

/-- A countable atomless clopen algebra admits a splitting measure with any
prescribed nonzero total in a countable atomless conical refinement monoid.
The fair sequence deals with each triple (clopen, left label, right label). -/
theorem exists_splitting_measure (C : Chart) (countC : CountableIndex C.Piece)
    (inh : ∃ x, C.support x) (AC : AtomlessChart C) (countM : CountableIndex M) (AM : AtomlessMonoid M)
    (refine : DecompositionProfiles.BinaryRefinement M) (total : M) (nonzero : total≠0) :
    ∃ μ : Measure C M, μ.label C.full=total ∧ μ.Splits := by
  classical
  obtain ⟨schedule,onto⟩ := countablePair countC (countablePair countM countM)
  obtain ⟨x,hx⟩ := inh
  let start : Tree C M C.full total := .atom (iff_of_false nonzero (fun no => no x hx))
  let stage (n : Nat) : Tree C M C.full total :=
    Nat.rec start (fun i t => (step AC AM refine t (schedule i)).choose) n
  have advances (n : Nat) : (stage n).Preserves (stage (n+1)) ∧
      Met (stage (n+1)) (schedule n).1 (schedule n).2.1 (schedule n).2.2 :=
    (step AC AM refine (stage n) (schedule n)).choose_spec
  have later {i k : Nat} (h : i≤k) : (stage i).Preserves (stage k) := by
    induction k with
    | zero => have eq : i=0 := by omega
              subst i; exact fun _ d => ⟨d,rfl⟩
    | succ k ih =>
      by_cases e : i=k+1
      · subst i; exact fun _ d => ⟨d,rfl⟩
      · intro u du
        obtain ⟨d,hv⟩ := ih (by omega) u du
        obtain ⟨d',hv'⟩ := (advances k).1 u d
        exact ⟨d',hv'.trans hv⟩
  have witnessed (u : C.Piece) : ∃ n, (stage n).Decides u := by
    obtain ⟨n,h⟩ := onto (u,0,0)
    have met := (advances n).2
    rw [h] at met
    exact ⟨n+1,met.1⟩
  let label (u : C.Piece) := (stage (witnessed u).choose).mass u
  have stable (n : Nat) {u : C.Piece} (du : (stage n).Decides u) :
      label u=(stage n).mass u := by
    let i := (witnessed u).choose
    have d : (stage i).Decides u := (witnessed u).choose_spec
    have p := later (Nat.le_max_left i n) u d
    have q := later (Nat.le_max_right i n) u du
    exact p.2.symm.trans q.2
  let μ : Measure C M := {
    label := label
    zero_iff := by
      intro u
      obtain ⟨n,d⟩ := witnessed u
      rw [stable n d,(stage n).zero_test d]
      exact ⟨fun h y uy => h y (u.sub y uy) uy,fun h y _ => h y⟩
    add := by
      intro a l r P
      obtain ⟨i,di⟩ := witnessed a
      obtain ⟨j,dj⟩ := witnessed l
      obtain ⟨k,dk⟩ := witnessed r
      let n := max i (max j k)
      have da := (later (show i≤n from Nat.le_max_left _ _) a di).1
      have dl := (later (show j≤n from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) l dj).1
      have dr := (later (show k≤n from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) r dk).1
      rw [stable n dl,stable n dr,stable n da]
      exact (stage n).additivity P da dl dr }
  refine ⟨μ,?_,?_⟩
  · have all := (stage 0).entire (u:=C.full) (fun _ => id)
    exact (stable 0 all.1).trans all.2
  · intro a v w eq
    obtain ⟨i,hi⟩ := onto (a,v,w)
    have request := (advances i).2
    rw [hi] at request
    obtain ⟨l,r,P,dl,le,dr,re⟩ := request.2 (eq.trans (stable (i+1) request.1))
    exact ⟨l,r,P,(stable (i+1) dl).trans le,(stable (i+1) dr).trans re⟩

end FaithfulBorel.RigidKetonen.PierceStone.MeasureTree

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.Saturated
open DoubleTrace PiercePartitions DecompositionProfiles
variable {S : CountableMonoid} (T : Saturated S)

/-- The upper compatible pair with the specified terminal index and genuine
bottom trace. The lower projected value is already fixed by that index. -/
def pack (x : T.space.Carrier) (t : LevelZero) (h : T.model.trace.map x=project₀ t) : T.labels.Upper :=
  ⟨T.profile.profile x,⟨T.label x,t,h⟩,T.profile.trace_profile x⟩

theorem unpack (a : T.labels.Upper) :
    ∃ x, ∃ h : T.model.trace.map x=project₀ a.right.right, T.pack x a.right.right h=a := by
  obtain ⟨x,hx⟩ := T.profile.profile_surj a.left
  have hl : T.label x=a.right.left :=
    (T.profile.trace_profile x).symm.trans ((congrArg T.profile.trace hx).trans a.compatible)
  have h := (congrArg (fun w : T.Values => w.val.germ) hl).trans a.right.compatible
  exact ⟨x,h,PairDiagram.Pair.ext hx (PairDiagram.Pair.ext hl rfl)⟩

theorem upper_ext {a b : T.labels.Upper} (idx : a.left=b.left) (tr : a.right.right=b.right.right) :
    a=b := PairDiagram.Pair.ext idx (PairDiagram.Pair.ext
      (a.compatible.symm.trans ((congrArg T.profile.trace idx).trans b.compatible)) tr)

theorem dom (w : T.Values) : ∃ t : LevelZero, project₀ t=T.labels.totalLabel w := by
  obtain ⟨x,rfl⟩ := T.label_surj w
  change ∃ t : LevelZero, project₀ t=T.model.trace.map x
  exact T.genuine _ ⟨x,_,T.model.closed.single x,by simp⟩

theorem zero_trace_iff (a : T.labels.Upper) : a.right.right=0 ↔ a=0 := by
  refine ⟨?_,fun e => e ▸ rfl⟩
  obtain ⟨x,h,hx⟩ := T.unpack a
  intro ht
  change _ = project₀ _ at h
  have eq : x=0 := T.model.trace.reflectZero x (h.trans (congrArg project₀ ht))
  exact T.upper_ext ((congrArg PairDiagram.Pair.left hx).symm.trans (congrArg T.profile.profile eq)) ht

theorem countable_labels : CountableIndex T.labels.Upper := by
  classical
  let enum := T.space.countable.choose
  have henum := T.space.countable.choose_spec
  let idx (a : T.labels.Upper) := (T.unpack a).choose
  have hx (a : T.labels.Upper) : T.profile.profile (idx a) = a.left :=
    congrArg PairDiagram.Pair.left (T.unpack a).choose_spec.choose_spec
  let code (a : T.labels.Upper) := SpecialSplit.pairCode (henum (idx a)).choose (fiberCode a.right.right.val)
  have inj {a b : T.labels.Upper} (e : code a=code b) : a=b := by
    obtain ⟨p,q⟩ := SpecialSplit.pairCode_injective e
    have z := (henum (idx a)).choose_spec.symm.trans ((congrArg enum p).trans (henum (idx b)).choose_spec)
    have left := (hx a).symm.trans ((congrArg T.profile.profile z).trans (hx b))
    have same := a.compatible.symm.trans ((congrArg T.profile.trace left).trans b.compatible)
    have hg := a.right.compatible.symm.trans ((congrArg T.labels.totalLabel same).trans b.right.compatible)
    exact T.upper_ext left (Subtype.ext (fiberCode_injective hg q))
  let read (n : Nat) := if h : ∃ a, code a=n then h.choose else 0
  refine ⟨read,fun a => ⟨code a,?_⟩⟩
  have yes : ∃ b, code b=code a := ⟨a,rfl⟩
  simp only [read,dif_pos yes]
  exact inj yes.choose_spec

/-- Every nonzero label splits into two positive labels. The additional
positive piece is the constant-zero function, which the trace monoid
distinguishes from its adjoined identity. -/
theorem atomless (a : T.labels.Upper) (ha : a ≠ 0) :
    ∃ b c : T.labels.Upper, b≠0 ∧ c≠0 ∧ b+c=a := by
  have hg : T.model.trace.map 0=project₀ zeroFunction :=
    T.model.trace.zero.trans (germ_of_finite (t := zeroFunction.val) ⟨0,fun _ _ => rfl⟩).symm
  let b := T.pack 0 zeroFunction hg
  refine ⟨b,a,fun h => zeroFunction_ne (congrArg (fun x : T.labels.Upper => x.right.right) h),ha,?_⟩
  exact T.upper_ext (MonoidLaws.zero_add a.left) (zeroFunction_add (fun h => ha ((T.zero_trace_iff a).mp h)))

private def pairVec {A : Type} (a b : A) : Fin 2 → A := fun i => if i.val=0 then a else b
private theorem vsum_two {A : Type} [Add A] [Zero A] [MonoidLaws A] (v : Fin 2 → A) :
    vsum v = v 0+v 1 := by simp only [vsum_cons,vsum_nil,MonoidLaws.add_zero]; rfl
private theorem pairVec_sum {A : Type} [Add A] [Zero A] [MonoidLaws A] (a b : A) :
    vsum (pairVec a b) = a+b := vsum_two _
private theorem both (P : Fin 2 → Prop) (h₀ : P 0) (h₁ : P 1) (i : Fin 2) : P i := by
  have bound := i.isLt
  by_cases h : i.val=0
  · exact (show (0 : Fin 2)=i from Fin.ext h.symm) ▸ h₀
  · exact (show (1 : Fin 2)=i from Fin.ext (by omega)) ▸ h₁

/-- Refinement for the concrete upper monoid. The projected indices give
the four terminal cells; Pierce 2.11.2 then fits their traces to both
sets of prescribed margins. -/
theorem upper_refinement : BinaryRefinement T.labels.Upper := by
  intro A B C D eq
  obtain ⟨a,ha⟩ := T.profile.profile_surj A.left
  obtain ⟨b,hb⟩ := T.profile.profile_surj B.left
  obtain ⟨c,hc⟩ := T.profile.profile_surj C.left
  obtain ⟨d,hd⟩ := T.profile.profile_surj D.left
  have e : a+b=c+d := T.profile.profile_inj (by
    rw [T.profile.profile_map_add,T.profile.profile_map_add,ha,hb,hc,hd]
    exact congrArg PairDiagram.Pair.left eq)
  obtain ⟨p,q,r,s,h₁,h₂,h₃,h₄⟩ := T.matrix a b c d e
  let arr := pairVec (pairVec p q) (pairVec r s)
  let row := pairVec A.right B.right
  let col := pairVec C.right D.right
  have labelEq (x : T.space.Carrier) (v : T.labels.Upper) (h : T.profile.profile x=v.left) :
      T.label x=v.right.left :=
    (T.profile.trace_profile x).symm.trans ((congrArg T.profile.trace h).trans v.compatible)
  have hrow : ∀ i, vsum (fun j => T.label (arr i j))=(row i).left := by
    apply both
    · rw [vsum_two]; exact (T.label_add p q).symm.trans ((congrArg T.label h₁.symm).trans (labelEq a A ha))
    · rw [vsum_two]; exact (T.label_add r s).symm.trans ((congrArg T.label h₂.symm).trans (labelEq b B hb))
  have hcol : ∀ j, vsum (fun i => T.label (arr i j))=(col j).left := by
    apply both
    · rw [vsum_two]; exact (T.label_add p r).symm.trans ((congrArg T.label h₃.symm).trans (labelEq c C hc))
    · rw [vsum_two]; exact (T.label_add q s).symm.trans ((congrArg T.label h₄.symm).trans (labelEq d D hd))
  obtain ⟨u,values,rows,cols⟩ := T.labels.upper_prescribed_matrix T.dom row col
    (by rw [pairVec_sum,pairVec_sum]; exact congrArg PairDiagram.Pair.right eq)
    (fun i j => T.label (arr i j)) hrow hcol
  let v (i j : Fin 2) : T.labels.Upper := ⟨T.profile.profile (arr i j),u i j,
    (T.profile.trace_profile _).trans (values _ _).symm⟩
  have margin (x y z : T.space.Carrier) (eqn : x=y+z) (a : T.labels.Upper)
      (hx : T.profile.profile x=a.left) (b c : T.labels.Upper)
      (hb : b.left=T.profile.profile y) (hc : c.left=T.profile.profile z)
      (rr : b.right+c.right=a.right) : a=b+c := by
    apply PairDiagram.Pair.ext _ rr.symm
    change a.left=b.left+c.left
    erw [← hx,eqn,T.profile.profile_map_add,hb,hc]
    rfl
  exact ⟨v 0 0,v 0 1,v 1 0,v 1 1,
    margin _ _ _ h₁ A ha _ _ rfl rfl ((vsum_two _).symm.trans (rows 0)),
    margin _ _ _ h₂ B hb _ _ rfl rfl ((vsum_two _).symm.trans (rows 1)),
    margin _ _ _ h₃ C hc _ _ rfl rfl ((vsum_two _).symm.trans (cols 0)),
    margin _ _ _ h₄ D hd _ _ rfl rfl ((vsum_two _).symm.trans (cols 1))⟩

end FaithfulBorel.RigidKetonen.PierceSubmodels.Saturated

namespace FaithfulBorel.RigidKetonen.PierceStone

private def emptyKernel : Space where
  Point := Empty
  clopen _ := True
  whole := trivial
  compl_clopen _ := trivial
  inter_clopen _ _ := trivial
  separates := fun {x} => nomatch x
  compact := fun _ _ _ => ⟨[],fun _ h => by simp at h,fun x => nomatch x⟩

private theorem countableEmpty : CountableIndex (Attach.Clopens emptyKernel) :=
  ⟨fun _ => ⟨fun _ => False,trivial⟩,fun _ => ⟨0,Subtype.ext (funext (fun x => nomatch x))⟩⟩

private def emptyMeasure (M : Type) [Add M] [Zero M] [MonoidLaws M] :
    Measure emptyKernel.wholeChart M where
  label _ := 0
  zero_iff _ := ⟨(fun _ x => nomatch x),fun _ => rfl⟩
  add _ := MonoidLaws.zero_add _

private theorem splitsEmpty (M : Type) [Add M] [Zero M] [MonoidLaws M] : (emptyMeasure M).Splits := by
  intro a v w eq
  obtain ⟨rfl,rfl⟩ := MonoidLaws.conical _ _ eq
  exact ⟨a,a,⟨(fun x => nomatch x),(fun x => nomatch x)⟩,rfl,rfl⟩

/-- A countable perfect measured kernel for every label of a monoid. -/
structure MeasuredKernels (M : Type) [Add M] [Zero M] where
  K : M → Space
  countable : ∀ a, CountableIndex (Attach.Clopens (K a))
  perfect : ∀ a, Attach.NoIsolated (K a)
  measure : ∀ a, Measure (K a).wholeChart M
  splits : ∀ a, (measure a).Splits
  total : ∀ a, (measure a).label (K a).wholeChart.full=a

/-- A positive label uses Cantor space. Zero uses the empty perfect kernel. -/
noncomputable def measuredKernels (M : Type) [Add M] [Zero M] [MonoidLaws M]
    (cnt : CountableIndex M) (atomless : MeasureTree.AtomlessMonoid M)
    (refines : DecompositionProfiles.BinaryRefinement M) : MeasuredKernels M := by
  classical
  have realize (a : M) : ∃ K : Space, ∃ μ : Measure K.wholeChart M,
      CountableIndex (Attach.Clopens K) ∧ Attach.NoIsolated K ∧ μ.Splits ∧ μ.label K.wholeChart.full = a := by
    by_cases zero : a=0
    · subst a
      exact ⟨emptyKernel,emptyMeasure M,countableEmpty,(fun x => nomatch x),splitsEmpty M,rfl⟩
    · obtain ⟨μ,total,split⟩ := MeasureTree.exists_splitting_measure Cantor.space.wholeChart
        (Cantor.space.countableWhole Cantor.countable) ⟨fun _ => false,trivial⟩
        (MeasureTree.atomlessChart_of_noIsolated _ Cantor.perfect) cnt atomless refines a zero
      exact ⟨Cantor.space,μ,Cantor.countable,Cantor.perfect,split,total⟩
  let kernel a := (realize a).choose
  let μ a := (realize a).choose_spec.choose
  have someData a := (realize a).choose_spec.choose_spec
  exact ⟨kernel,fun a => (someData a).1,fun a => (someData a).2.1,μ,
    fun a => (someData a).2.2.1,fun a => (someData a).2.2.2⟩

end FaithfulBorel.RigidKetonen.PierceStone

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.Saturated
variable {S : CountableMonoid} (T : Saturated S)

/-- These are actual measures on countable clopen algebras, simultaneously
for all canonical upper labels associated with the terminal model. -/
noncomputable def measured_kernels : PierceStone.MeasuredKernels T.labels.Upper :=
  PierceStone.measuredKernels _ T.countable_labels T.atomless T.upper_refinement

end FaithfulBorel.RigidKetonen.PierceSubmodels.Saturated

namespace FaithfulBorel.RigidKetonen.PierceSubmodels

/-- The information about measured clopens that a rank-preserving Boolean
isomorphism transports across binary partitions. -/
structure LabelBisimulation (L : Type) [Add L] [Zero L] (trace : L → DoubleTrace)
    (R : L → L → Prop) : Prop where
  zero_iff : ∀ {a b}, R a b → (a=0 ↔ b=0)
  height_eq : ∀ {a b}, R a b → (trace a).height = (trace b).height
  forth : ∀ {a b}, R a b → ∀ p q, p+q=a → ∃ u v, u+v=b ∧ R p u ∧ R q v
  back : ∀ {a b}, R a b → ∀ p q, p+q=b → ∃ u v, u+v=a ∧ R u p ∧ R v q

theorem LabelBisimulation.flip {L : Type} [Add L] [Zero L] {trace : L → DoubleTrace}
    {R : L → L → Prop} (h : LabelBisimulation L trace R) :
    LabelBisimulation L trace (fun a b => R b a) where
  zero_iff r := (h.zero_iff r).symm
  height_eq r := (h.height_eq r).symm
  forth := h.back
  back := h.forth

end FaithfulBorel.RigidKetonen.PierceSubmodels

namespace FaithfulBorel.RigidKetonen.PierceStone.Chart

open Vaught (Partition)
open PierceSubmodels (LabelBisimulation)

variable {C D : Chart} {L : Type} [Add L] [Zero L]

private theorem image_mem (e : Collapse.Iso C.algebra D.algebra) (y : D.Pt) (u : C.Piece) :
    (e.toFun u).region y.val ↔ u.region (pointMap e.symm y).val := by
  have h := pointMap_mem e (pointMap e.symm y) u
  rw [point_right] at h
  exact h

/-- An order isomorphism of clopen algebras takes each actual binary
partition to a binary partition of the image. -/
theorem partition_image (e : Collapse.Iso C.algebra D.algebra) {u l r : C.Piece} (p : Partition u l r) :
    Partition (e.toFun u) (e.toFun l) (e.toFun r) where
  cover y := by
    by_cases hy : D.support y
    · let z : D.Pt := ⟨y,hy⟩
      change (e.toFun u).region z.val ↔ (e.toFun l).region z.val ∨ (e.toFun r).region z.val
      rw [image_mem e z u,image_mem e z l,image_mem e z r,p.cover]
    · exact ⟨fun h => False.elim (hy ((e.toFun u).sub _ h)),
        fun h => False.elim (hy (h.elim ((e.toFun l).sub _) ((e.toFun r).sub _)))⟩
  disjoint y hl hr := by
    let z : D.Pt := ⟨y,(e.toFun l).sub _ hl⟩
    exact p.disjoint _ ((image_mem e z l).mp hl) ((image_mem e z r).mp hr)

theorem height_of_rank_iso (e : Collapse.Iso C.algebra D.algebra)
    (V : HeightValuation C) (W : HeightValuation D)
    (ranks : ∀ p : C.Pt, V.rank p.val = W.rank (pointMap e p).val) (u : C.Piece) :
    V.height u=W.height (e.toFun u) := by
  apply Height.ext
  intro k
  erw [V.height_bound_iff,W.height_bound_iff]
  constructor
  · intro h y hy
    let q : D.Pt := ⟨y,(e.toFun u).sub y hy⟩
    have b := h _ ((image_mem e q u).mp hy)
    rw [ranks (pointMap e.symm q),point_right] at b
    exact b
  · intro h x hx
    let p : C.Pt := ⟨x,u.sub _ hx⟩
    have b := h _ ((pointMap_mem e p u).mpr hx)
    rw [← ranks p] at b
    exact b

/-- The graph of the induced correspondence between measured clopens is
a bisimulation of their labels. -/
theorem measured_bisimulation (μ : Measure C L) (ν : Measure D L)
    (t : L → DoubleTrace) (tz : t 0=.identity) (ta : ∀ x y, t (x+y)=DoubleTrace.plus (t x) (t y))
    (hμ : μ.Splits) (hν : ν.Splits) (e : Collapse.Iso C.algebra D.algebra)
    (ranks : ∀ p : C.Pt, (μ.heightValuation t tz ta).rank p.val =
      (ν.heightValuation t tz ta).rank (pointMap e p).val) :
    LabelBisimulation L t (fun a b => ∃ u : C.Piece, μ.label u=a ∧ ν.label (e.toFun u)=b) where
  zero_iff := by
    rintro _ _ ⟨u,rfl,rfl⟩
    erw [μ.zero_iff,ν.zero_iff]
    constructor
    · intro h y hy
      let q : D.Pt := ⟨y,(e.toFun u).sub _ hy⟩
      exact h _ ((image_mem e q u).mp hy)
    · intro h x hx
      let p : C.Pt := ⟨x,u.sub _ hx⟩
      exact h _ ((pointMap_mem e p u).mpr hx)
  height_eq := by
    rintro _ _ ⟨u,rfl,rfl⟩
    exact height_of_rank_iso e _ _ ranks u
  forth := by
    rintro _ _ ⟨u,rfl,rfl⟩ a b hab
    obtain ⟨l,r,part,hl,hr⟩ := hμ u a b hab
    exact ⟨ν.label (e.toFun l),ν.label (e.toFun r),ν.add (partition_image e part),⟨l,hl,rfl⟩,⟨r,hr,rfl⟩⟩
  back := by
    rintro _ _ ⟨u,rfl,rfl⟩ a b hab
    obtain ⟨l,r,part,hl,hr⟩ := hν (e.toFun u) a b hab
    have inv := partition_image e.symm part
    change Partition (e.invFun (e.toFun u)) (e.invFun l) (e.invFun r) at inv
    erw [e.left] at inv
    exact ⟨μ.label (e.invFun l),μ.label (e.invFun r),μ.add inv,
      ⟨e.invFun l,rfl,by erw [e.right,hl]⟩,⟨e.invFun r,rfl,by erw [e.right,hr]⟩⟩

/-- A rank-preserving isomorphism between splitting measures preserves
the total label whenever the algebraic bisimulation relation is rigid. -/
theorem bisimulation_invariant
    (t : L → DoubleTrace) (tz : t 0=.identity) (ta : ∀ x y, t (x+y)=DoubleTrace.plus (t x) (t y))
    (rigid : ∀ R, LabelBisimulation L t R → ∀ {a b}, R a b → a=b)
    (μ : Measure C L) (ν : Measure D L) (hμ : μ.Splits) (hν : ν.Splits)
    (e : Collapse.Iso C.algebra D.algebra)
    (ranks : ∀ p : C.Pt, (μ.heightValuation t tz ta).rank p.val =
      (ν.heightValuation t tz ta).rank (pointMap e p).val) :
    μ.label C.full=ν.label D.full :=
  rigid _ (measured_bisimulation μ ν t tz ta hμ hν e ranks)
    ⟨C.full,rfl,congrArg ν.label (show e.toFun C.full=D.full from e.top)⟩

end FaithfulBorel.RigidKetonen.PierceStone.Chart

namespace FaithfulBorel.RigidKetonen
open PierceStone
namespace DoubleTrace

def coord : DoubleTrace → Option Nat → Option Nat
  | .identity, _ => some 0
  | .values f, i => f i

def Capacity (n : Nat) : Option Nat → Prop
  | none => True
  | some k => n ≤ k

def coordHeight : Option Nat → Option Nat := Option.map Nat.succ

theorem coord_plus (u v : DoubleTrace) (i) :
    coord (plus u v) i=sumAt (coord u i) (coord v i) := by
  cases u with
  | identity =>
    cases v with
    | identity => rfl
    | values f => change f i = sumAt (some 0) (f i); cases f i <;> simp [sumAt]
  | values f =>
    cases v with
    | identity => change f i = sumAt (f i) (some 0); cases f i <;> simp [sumAt]
    | values _ => rfl

theorem capacity_sum {a b : Option Nat} {n m} (h : Capacity n a) (k : Capacity m b) :
    Capacity (n+m) (sumAt a b) := by
  cases a <;> cases b <;> simp_all [sumAt,Capacity,Nat.add_le_add]

/-- A trace of height 1+ξ contributes a positive count at ξ. At ω
admissibility excludes unbounded finite support with a zero last coordinate. -/
theorem height_contributes (t : LevelZero) (i : Option Nat)
    (h : t.val.height=coordHeight i) : Capacity 1 (coord t.val i) := by
  rcases t with ⟨v,valid⟩
  change v.height=coordHeight i at h
  change Capacity 1 (coord v i)
  cases v with
  | identity =>
    rw [height_identity] at h
    cases i <;> simp [coordHeight] at h
  | values f =>
    cases i with
    | none =>
      cases e : f none with
      | none => simp [coord,e,Capacity]
      | some k =>
        change Capacity 1 (f none)
        rw [e]
        change 1≤k
        by_cases z : k=0
        · subst k
          rcases valid with ⟨b,hb⟩ | ⟨top,_⟩ | ⟨top,_⟩
          · have c := (height_bound (.values f) b).mpr ⟨e,hb⟩
            rw [h] at c
            exact c.elim
          · simp [e] at top
          · simp [e] at top
        · omega
    | some i =>
      have all := (height_bound (.values f) (i+1)).mp
        (show Height.AtMost (height (.values f)) (i+1) from h.symm ▸ Nat.le_refl (i+1))
      change Capacity 1 (f (some i))
      cases e : f (some i) with
      | none => trivial
      | some k =>
        change 1≤k
        by_cases z : k=0
        · subst k
          have b := (height_bound (.values f) i).mpr ⟨all.1,fun j hj => by
            by_cases eqn : j=i
            · exact eqn.symm ▸ e
            · exact all.2 j (by omega)⟩
          rw [h] at b
          exact False.elim (Nat.not_succ_le_self _ b)
        · omega

private def cutoff (i : Option Nat) := (i.getD 0)+1
private theorem away_index (i : Option Nat) {n} (h : cutoff i≤n) : some n≠i := by
  cases i with
  | none => simp
  | some j =>
    intro e
    have eq := Option.some.inj e
    simp [cutoff] at h
    omega

def spike (i : Option Nat) : LevelZero :=
  ⟨.values (fun j => if j=i then some 1 else some 0), Or.inl ⟨cutoff i,fun _ hn => if_neg (away_index i hn)⟩⟩

theorem spike_germ (i) : germ (spike i).val=0 :=
  germ_of_finite ⟨cutoff i,fun _ hn => if_neg (away_index i hn)⟩

theorem spike_height (i) : (spike i).val.height=coordHeight i := by
  apply Height.ext
  intro n
  rw [height_bound]
  cases i with
  | none => simp [spike,HeightBound,coordHeight,Height.AtMost]
  | some k =>
    change (_ ∧ ∀ j ≥ n, (if some j=some k then some 1 else some 0)=some 0) ↔ k+1≤n
    constructor
    · intro h
      by_cases hk : n≤k
      · have nope := h.2 k hk
        simp at nope
      · omega
    · intro h
      exact ⟨rfl,fun j hj => if_neg (fun e => by have z := Option.some.inj e; omega)⟩

private def predAt (v : Option Nat) := v.map Nat.pred
private def rest (f : Option Nat → Option Nat) (i j : Option Nat) :=
  if j=i then predAt (f j) else f j

private theorem valid_rest (f) (h : (values f).Admissible) (i) :
    (values (rest f i)).Admissible := by
  rcases h with ⟨b,hb⟩ | ⟨hw,b,hb⟩ | ⟨hw,hb⟩
  · exact Or.inl ⟨max b (cutoff i),fun k hk => by
      simp [rest,away_index i (show cutoff i≤k by omega),hb k (by omega)]⟩
  · exact Or.inr (Or.inl ⟨by simp [rest,hw,predAt],max b (cutoff i), fun k hk => by
      simp [rest,away_index i (show cutoff i≤k by omega),hb k (by omega)]⟩)
  · refine Or.inr (Or.inr ⟨by simp [rest,hw,predAt],fun b => ?_⟩)
    obtain ⟨n,hn⟩ := hb b
    exact ⟨max n (cutoff i),fun k hk => by
      simpa [rest,away_index i (show cutoff i≤k by omega)] using hn k (by omega)⟩

theorem remove_spike (t : LevelZero) (i : Option Nat) (n) (h : Capacity (n+1) (coord t.val i)) :
    ∃ u : LevelZero, germ u.val=germ t.val ∧ spike i+u=t ∧ Capacity n (coord u.val i) := by
  rcases t with ⟨v,good⟩
  cases v with
  | identity =>
    change n+1≤0 at h
    omega
  | values f =>
    change Capacity (n+1) (f i) at h
    let u : LevelZero := ⟨values (rest f i),valid_rest f good i⟩
    refine ⟨u,Quotient.sound ⟨cutoff i,fun k hk => if_neg (away_index i hk)⟩,?_,?_⟩
    · apply Subtype.ext
      apply congrArg values
      funext j
      change sumAt (if j=i then some 1 else some 0) (rest f i j)=f j
      by_cases e : j=i
      · subst j
        cases val : f i with
        | none => simp [rest,predAt,sumAt,val]
        | some k =>
          rw [val] at h
          change n+1≤k at h
          cases k with
          | zero => omega
          | succ k => simp [rest,predAt,sumAt,val,Nat.add_comm]
      · simp only [rest,if_neg e]
        cases f j <;> simp [sumAt]
    · change Capacity n (rest f i i)
      simp only [rest,if_pos rfl]
      cases val : f i with
      | none => trivial
      | some k =>
        rw [val] at h
        change n+1≤k at h
        change n≤k.pred
        cases k with
        | zero => omega
        | succ k => exact Nat.le_of_succ_le_succ h

theorem capacity_ext {a b : Option Nat} (h : ∀ n, Capacity n a ↔ Capacity n b) : a=b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some k => exact False.elim (Nat.not_succ_le_self _ ((h (k+1)).mp trivial))
  | some m =>
    cases b with
    | none => exact False.elim (Nat.not_succ_le_self _ ((h (m+1)).mpr trivial))
    | some k => exact congrArg some (Nat.le_antisymm ((h m).mp (Nat.le_refl _)) ((h k).mpr (Nat.le_refl _)))

end DoubleTrace

namespace PierceSubmodels.Saturated
open DoubleTrace PiercePartitions
variable {S : CountableMonoid} (T : Saturated S)

inductive HeightPieces (i : Option Nat) : Nat → T.labels.Upper → Prop
  | nil (a) : HeightPieces i 0 a
  | cons {a b n} : (T.labels.trace a).height=coordHeight i → HeightPieces i n b →
      HeightPieces i (n+1) (a+b)

/-- Counts of disjoint pieces of height 1+ξ recover exactly the capacity of
coordinate ξ of the trace, including finite support, full, and ω cases. -/
theorem capacity_iff (a : T.labels.Upper) (i n) :
    Capacity n (coord (T.labels.trace a) i) ↔ T.HeightPieces i n a := by
  constructor
  · induction n generalizing a with
    | zero => exact fun _ => .nil _
    | succ n ih =>
      intro cap
      obtain ⟨u,hu,su,hcap⟩ := remove_spike a.right.right i n cap
      obtain ⟨x,h,hx⟩ := T.unpack a
      let g := T.pack 0 (spike i) (T.model.trace.zero.trans (spike_germ i).symm)
      let b := T.pack x u (h.trans hu.symm)
      have projected : T.profile.profile x = a.left := congrArg PairDiagram.Pair.left hx
      have eqn : g+b=a := T.upper_ext ((MonoidLaws.zero_add (T.profile.profile x)).trans projected) su
      exact eqn ▸ HeightPieces.cons (a:=g) (b:=b) (spike_height i) (ih b hcap)
  · intro h
    induction h with
    | nil a => cases coord (T.labels.trace a) i <;> simp [Capacity]
    | @cons a b n ha _ ih =>
      change Capacity (n+1) (coord (plus (T.labels.trace a) (T.labels.trace b)) i)
      rw [coord_plus,Nat.add_comm n 1]
      exact capacity_sum (height_contributes a.right.right i ha) ih

private theorem move_heights {R} (H : LabelBisimulation T.labels.Upper T.labels.trace R)
    {i n a} (h : T.HeightPieces i n a) {b} (r : R a b) : T.HeightPieces i n b := by
  induction h generalizing b with
  | nil => exact .nil _
  | @cons x y n ht _ ih =>
    obtain ⟨u,v,e,xu,yv⟩ := H.forth r x y rfl
    exact e ▸ HeightPieces.cons ((H.height_eq xu).symm.trans ht) (ih yv)

theorem trace_recovered {R} (H : LabelBisimulation T.labels.Upper T.labels.trace R)
    {a b} (h : R a b) : T.labels.trace a = T.labels.trace b := by
  have coords (i) : coord (T.labels.trace a) i = coord (T.labels.trace b) i :=
    capacity_ext (fun n => (T.capacity_iff a i n).trans ((Iff.intro
      (fun x => T.move_heights H x h) (fun y => T.move_heights H.flip y h)).trans (T.capacity_iff b i n).symm))
  have empty (x : T.labels.Upper) : T.labels.trace x=.identity ↔ x=0 := by
    constructor
    · exact fun he => (T.zero_trace_iff x).mp (Subtype.ext he)
    · exact fun he => he ▸ rfl
  cases ha : T.labels.trace a with
  | identity => exact ((empty b).mpr ((H.zero_iff h).mp ((empty a).mp ha))).symm
  | values f =>
    cases hb : T.labels.trace b with
    | identity =>
      have eqn := (empty a).mpr ((H.zero_iff h).mpr ((empty b).mp hb))
      rw [ha] at eqn
      cases eqn
    | values g =>
      apply congrArg values
      exact funext (fun i => by simpa only [ha,hb,coord] using coords i)

end PierceSubmodels.Saturated
end FaithfulBorel.RigidKetonen

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.Saturated

open DecompositionProfiles PiercePartitions
variable {S : CountableMonoid} (T : Saturated S)

private theorem inProfile {M L : Type} [Zero M] [Add M] [MonoidLaws M]
    {E : M → M → Prop} (θ : M → L) (same : ∀ {x y}, E x y → θ x=θ y)
    (forth : ∀ {x y}, E x y → ∀ p q, p+q=x → ∃ u v, u+v=y ∧ E p u ∧ E q v)
    {x y w} (rel : E x y) (source : decompositionProfile θ x w) : decompositionProfile θ y w := by
  obtain ⟨xs,ne,rfl,rfl⟩ := source
  induction xs generalizing y with
  | nil => exact False.elim (ne rfl)
  | cons a tail ih =>
    cases tail with
    | nil =>
      have r : E a y := by simpa only [total,MonoidLaws.add_zero] using rel
      exact ⟨[y],by simp,MonoidLaws.add_zero _,by simp [same r]⟩
    | cons b bs =>
      obtain ⟨u,v,eq,hu,hv⟩ := forth rel a (total (b::bs)) rfl
      obtain ⟨ys,_,sum,w⟩ := ih (by simp) hv
      exact ⟨u::ys,by simp,by simp only [total,sum,eq],by simp only [List.map_cons,w,same hu]⟩

private theorem label_at (a : T.labels.Upper) (x : T.space.Carrier) (h : T.profile.profile x=a.left) :
    T.label x=a.right.left :=
  (T.profile.trace_profile x).symm.trans ((congrArg T.profile.trace h).trans a.compatible)

private theorem split_at (a : T.labels.Upper) (p q : T.space.Carrier)
    (h : T.profile.profile (p+q)=a.left) :
    ∃ u v : T.labels.Upper, u+v=a ∧ T.profile.profile p=u.left ∧ T.profile.profile q=v.left := by
  have sum : total [T.label p,T.label q]=a.right.left :=
    (congrArg (T.label p+·) (MonoidLaws.add_zero _)).trans ((T.label_add _ _).symm.trans (T.label_at a _ h))
  obtain ⟨xs,hx,ht⟩ := T.labels.realize_word T.dom a.right _ (by simp) sum
  cases xs with
  | nil => cases hx
  | cons u xs =>
    cases xs with
    | nil => have no := congrArg List.length hx; simp at no
    | cons v xs =>
      obtain ⟨hu,hrest⟩ := List.cons.inj hx
      obtain ⟨hv,hx⟩ := List.cons.inj hrest
      obtain rfl := List.map_eq_nil_iff.mp hx
      let a₁ : T.labels.Upper := ⟨T.profile.profile p,u,(T.profile.trace_profile _).trans hu.symm⟩
      let a₂ : T.labels.Upper := ⟨T.profile.profile q,v,(T.profile.trace_profile _).trans hv.symm⟩
      exact ⟨a₁,a₂,PairDiagram.Pair.ext ((T.profile.profile_map_add _ _).symm.trans h)
        (by change u+v=a.right; simpa only [total,MonoidLaws.add_zero] using ht),rfl,rfl⟩

private def IndexRel (R : T.labels.Upper → T.labels.Upper → Prop) (x y : T.space.Carrier) : Prop :=
  ∃ a b, R a b ∧ T.profile.profile x=a.left ∧ T.profile.profile y=b.left

private theorem invert {R} {x y} (h : T.IndexRel R x y) : T.IndexRel (fun a b => R b a) y x := by
  obtain ⟨a,b,rel,hx,hy⟩ := h
  exact ⟨b,a,rel,hy,hx⟩

private theorem index_forth {R} (H : LabelBisimulation T.labels.Upper T.labels.trace R)
    {x y} (h : T.IndexRel R x y) (p q : T.space.Carrier) (sum : p+q=x) :
    ∃ u v, u+v=y ∧ T.IndexRel R p u ∧ T.IndexRel R q v := by
  obtain ⟨a,b,rel,hx,hy⟩ := h
  obtain ⟨p',q',eq,hp,hq⟩ := T.split_at a p q (sum ▸ hx)
  obtain ⟨u',v',eq',ru,rv⟩ := H.forth rel _ _ eq
  obtain ⟨u,hu⟩ := T.profile.profile_surj u'.left
  obtain ⟨v,hv⟩ := T.profile.profile_surj v'.left
  have e : T.profile.profile (u+v)=T.profile.profile y := by
    rw [T.profile.profile_map_add,hu,hv,hy]
    exact congrArg PairDiagram.Pair.left eq'
  exact ⟨u,v,T.profile.profile_inj e,⟨_,_,ru,hp,hu⟩,⟨_,_,rv,hq,hv⟩⟩

private theorem equal_profile {R} (H : LabelBisimulation T.labels.Upper T.labels.trace R)
    {L : Type} (θ : T.space.Carrier → L) (same : ∀ {x y}, T.IndexRel R x y → θ x=θ y)
    {x y} (r : T.IndexRel R x y) : decompositionProfile θ x=decompositionProfile θ y := by
  funext w; apply propext
  exact ⟨inProfile θ same (T.index_forth H) r,
    inProfile (E:=T.IndexRel (fun a b => R b a)) θ (fun h => (same (T.invert h)).symm)
      (T.index_forth H.flip) (T.invert r)⟩

/-- Once the bottom traces of related elements are recovered, their
    permitted germ tuples are recovered by one use of back-and-forth.
    A second use recovers their profiles of terminal-model values. -/
theorem eq_of_related_traces {R} (H : LabelBisimulation T.labels.Upper T.labels.trace R)
    (sameTrace : ∀ {a b}, R a b → T.labels.trace a=T.labels.trace b) {a b} (h : R a b) : a=b := by
  have germs {p q} (r : T.IndexRel R p q) : T.model.trace.map p=T.model.trace.map q := by
    obtain ⟨u,v,ru,hu,hv⟩ := r
    have project (z : T.labels.Upper) (n : T.space.Carrier) (hn : T.profile.profile n=z.left) :
        T.model.trace.map n=DoubleTrace.germ (T.labels.trace z) :=
      (congrArg (fun w : T.Values => w.val.germ) (T.label_at z n hn)).trans z.right.compatible
    exact (project _ _ hu).trans ((congrArg DoubleTrace.germ (sameTrace ru)).trans (project _ _ hv).symm)
  have values {p q} (r : T.IndexRel R p q) : T.label p=T.label q := by
    apply Subtype.ext
    apply MeasureValue.ext
    exact (T.value_eq p).trans ((T.equal_profile H _ germs r).trans (T.value_eq q).symm)
  obtain ⟨x,hx⟩ := T.profile.profile_surj a.left
  obtain ⟨y,hy⟩ := T.profile.profile_surj b.left
  have ind : T.profile.profile x=T.profile.profile y := Subtype.ext (T.equal_profile H _ values ⟨a,b,h,hx,hy⟩)
  exact T.upper_ext (hx.symm.trans (ind.trans hy)) (Subtype.ext (sameTrace h))

/-- Rank preservation and binary back-and-forth recover every upper label. -/
theorem label_recovered {R} (H : LabelBisimulation T.labels.Upper T.labels.trace R) {a b} (h : R a b) : a=b :=
  T.eq_of_related_traces H (T.trace_recovered H) h

end FaithfulBorel.RigidKetonen.PierceSubmodels.Saturated

namespace FaithfulBorel.RigidKetonen.PierceSubmodels.Saturated
open PierceStone
variable {S : CountableMonoid} (T : Saturated S)

theorem trace_zero : T.labels.trace 0=.identity := rfl
theorem trace_add (a b : T.labels.Upper) :
    T.labels.trace (a+b)=DoubleTrace.plus (T.labels.trace a) (T.labels.trace b) := rfl

/-- For the actual upper monoid, a ranked isomorphism between pieces with
splitting measures determines the total label of the piece. -/
theorem local_label_invariant {C D : Chart} (μ : Measure C T.labels.Upper) (ν : Measure D T.labels.Upper)
    (hμ : μ.Splits) (hν : ν.Splits) (e : Collapse.Iso C.algebra D.algebra)
    (ranks : ∀ p : C.Pt, (μ.heightValuation T.labels.trace T.trace_zero T.trace_add).rank p.val =
      (ν.heightValuation T.labels.trace T.trace_zero T.trace_add).rank (Chart.pointMap e p).val) :
    μ.label C.full=ν.label D.full :=
  Chart.bisimulation_invariant _ _ _ (fun _ H _ _ h => T.label_recovered H h) μ ν hμ hν e ranks

/-- Each individual canonical label is realized by an actual countable
uniform Stone space whose Cantor–Bendixson height is its trace height. -/
theorem realizes_height (a : T.labels.Upper) : ∃ X : Space, CountableIndex X.wholeChart.Piece ∧
    X.wholeChart.Bounded ∧ X.nu (fun _ => True)=X.lambda (fun _ => True) ∧
    X.nu (fun _ => True)=(T.labels.trace a).height := by
  let F := T.measured_kernels
  obtain ⟨R,bd,ht⟩ := (F.measure a).uniform_space T.labels.trace T.trace_zero T.trace_add
    (F.countable a) (F.perfect a)
  exact ⟨R.X,R.X.countableWhole R.countable,bd,R.uniform,
    ht.trans (congrArg (fun b => (T.labels.trace b).height) (F.total a))⟩

end FaithfulBorel.RigidKetonen.PierceSubmodels.Saturated

namespace FaithfulBorel.RigidKetonen.PierceStone

/-- The clopen tests of a ranked space. On a kernel distinct ambient clopens
can define the same relative clopen. -/
structure RankedDomain where
  Pt : Type
  Piece : Type
  mem : Piece → Pt → Prop
  rank : Pt → Option Nat

def Chart.rankedPoints (C : Chart) (r : C.space.Point → Option Nat) : RankedDomain :=
  ⟨C.Pt,C.Piece,fun a p => a.region p.val,fun p => r p.val⟩

noncomputable def Chart.rankedKernel (C : Chart) : RankedDomain :=
  ⟨C.KernelPt,C.Piece,fun a p => a.region p.val,fun p => C.space.rank C.support p.val⟩

structure RankedHomeo (A B : RankedDomain) where
  toFun : A.Pt → B.Pt
  invFun : B.Pt → A.Pt
  left : ∀ p, invFun (toFun p)=p
  right : ∀ q, toFun (invFun q)=q
  image : ∀ a, ∃ b, ∀ p, A.mem a p ↔ B.mem b (toFun p)
  preimage : ∀ b, ∃ a, ∀ q, B.mem b q ↔ A.mem a (invFun q)
  rank_eq : ∀ p, A.rank p=B.rank (toFun p)

namespace RankedHomeo
variable {A B D : RankedDomain}

def symm (f : RankedHomeo A B) : RankedHomeo B A where
  toFun := f.invFun
  invFun := f.toFun
  left := f.right
  right := f.left
  image := f.preimage
  preimage := f.image
  rank_eq q := by simpa only [f.right] using (f.rank_eq (f.invFun q)).symm

def trans (f : RankedHomeo A B) (g : RankedHomeo B D) : RankedHomeo A D where
  toFun p := g.toFun (f.toFun p)
  invFun q := f.invFun (g.invFun q)
  left p := (congrArg f.invFun (g.left (f.toFun p))).trans (f.left p)
  right q := (congrArg g.toFun (f.right (g.invFun q))).trans (g.right q)
  image a := by
    obtain ⟨b,h⟩ := f.image a
    obtain ⟨c,k⟩ := g.image b
    exact ⟨c,fun x => (h x).trans (k _)⟩
  preimage c := by
    obtain ⟨b,k⟩ := g.preimage c
    obtain ⟨a,h⟩ := f.preimage b
    exact ⟨a,fun x => (k x).trans (h _)⟩
  rank_eq p := (f.rank_eq p).trans (g.rank_eq _)

def ofKernel {C D : Chart} (k : KernelMap C D) : RankedHomeo C.rankedKernel D.rankedKernel :=
  ⟨k.toFun,k.invFun,k.left,k.right,k.image_clopen,k.preimage_clopen,k.rank_eq⟩

def toKernel {C D : Chart} (k : RankedHomeo C.rankedKernel D.rankedKernel) : KernelMap C D :=
  ⟨k.toFun,k.invFun,k.left,k.right,k.image,k.preimage,k.rank_eq⟩

noncomputable def ofIso {C D : Chart} {r : C.space.Point → Option Nat} {s : D.space.Point → Option Nat}
    (e : Collapse.Iso C.algebra D.algebra) (rank : ∀ p : C.Pt, r p.val=s (Chart.pointMap e p).val) :
    RankedHomeo (C.rankedPoints r) (D.rankedPoints s) where
  toFun := Chart.pointMap e
  invFun := Chart.pointMap e.symm
  left := Chart.point_left e
  right := Chart.point_right e
  image a := ⟨e.toFun a,fun x => (Chart.pointMap_mem e x a).symm⟩
  preimage b := ⟨e.invFun b,fun y => (Chart.pointMap_mem e.symm y b).symm⟩
  rank_eq := rank

private theorem ext_piece {C : Chart} {a b : C.Piece} (h : ∀ p : C.Pt, a.region p.val ↔ b.region p.val) : a=b :=
  Chart.Piece.ext (fun x => ⟨fun ax => (h ⟨x,a.sub x ax⟩).mp ax,fun bx => (h ⟨x,b.sub x bx⟩).mpr bx⟩)

/-- On entire chart supports the relative clopen tests distinguish both
pieces and points, so the homeomorphism induces a genuine order isomorphism. -/
theorem exists_iso {C D : Chart} {r : C.space.Point → Option Nat} {s : D.space.Point → Option Nat}
    (f : RankedHomeo (C.rankedPoints r) (D.rankedPoints s)) :
    ∃ e : Collapse.Iso C.algebra D.algebra, ∀ p : C.Pt, r p.val=s (Chart.pointMap e p).val := by
  classical
  let F (a : C.Piece) : D.Piece := (f.image a).choose
  let G (b : D.Piece) : C.Piece := (f.preimage b).choose
  have ff (a : C.Piece) (p : C.Pt) : a.region p.val ↔ (F a).region (f.toFun p).val := (f.image a).choose_spec p
  have gg (b : D.Piece) (q : D.Pt) : b.region q.val ↔ (G b).region (f.invFun q).val := (f.preimage b).choose_spec q
  have left (a : C.Piece) : G (F a)=a := by
    apply ext_piece; intro p
    have h := ((ff a p).trans (gg (F a) (f.toFun p))).symm
    rwa [f.left p] at h
  have right (b : D.Piece) : F (G b)=b := by
    apply ext_piece; intro q
    have h := ((gg b q).trans (ff (G b) (f.invFun q))).symm
    rwa [f.right q] at h
  have ord (a b : C.Piece) : inside a.region b.region ↔ inside (F a).region (F b).region := by
    constructor
    · intro h y ay
      let q : D.Pt := ⟨y,(F a).sub y ay⟩
      let p := f.invFun q
      have eq : f.toFun p=q := f.right q
      change (F b).region q.val
      rw [← eq]
      apply (ff b p).mp
      apply h _; apply (ff a p).mpr
      rw [eq]; exact ay
    · intro h x ax
      let p : C.Pt := ⟨x,a.sub x ax⟩
      exact (ff b p).mpr (h _ ((ff a p).mp ax))
  let e := StrictPrincipal.fromOrder C.ops.bounds D.ops.bounds F G left right ord
  refine ⟨e,fun p => (f.rank_eq p).trans (congrArg (fun q : D.Pt => s q.val) ?_)⟩
  apply Subtype.ext
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,cl,keep,miss⟩ := D.space.separates ne
  let b := D.cut cl
  have h := (ff (G b) p).mpr
  have kb : b.region (f.toFun p).val := ⟨(f.toFun p).property,keep⟩
  have h' := (Chart.pointMap_mem e p (G b)).mpr (h ((right b).symm ▸ kb))
  change (F (G b)).region _ at h'
  rw [right] at h'
  exact miss h'.2

end RankedHomeo
end FaithfulBorel.RigidKetonen.PierceStone

namespace FaithfulBorel.RigidKetonen.PierceStone

namespace Measure
variable {C : Chart} {L : Type} [Add L] [Zero L] (μ : Measure C L)

def extendPiece (a : C.Piece) (v : (C.restrict a).Piece) : C.Piece :=
  ⟨v.region,v.cl,fun x vx => a.sub x (v.sub x vx)⟩

def restrict (a : C.Piece) : Measure (C.restrict a) L where
  label v := μ.label (extendPiece a v)
  zero_iff v := μ.zero_iff (extendPiece a v)
  add p := μ.add (show Vaught.Partition (extendPiece a _) (extendPiece a _) (extendPiece a _) from
    ⟨p.cover,p.disjoint⟩)

theorem restrict_full (a : C.Piece) : (μ.restrict a).label (C.restrict a).full=μ.label a := rfl

theorem restrict_splits (h : μ.Splits) (a : C.Piece) : (μ.restrict a).Splits := by
  intro b v w e
  obtain ⟨l,r,Q,le,re⟩ := h (extendPiece a b) v w e
  let l' : (C.restrict a).Piece := ⟨l.region,l.cl,fun x lx => b.sub x (Q.left_sub x lx)⟩
  let r' : (C.restrict a).Piece := ⟨r.region,r.cl,fun x rx => b.sub x (Q.right_sub x rx)⟩
  exact ⟨l',r',⟨Q.cover,Q.disjoint⟩,le,re⟩

theorem countable_restrict (h : CountableIndex C.Piece) (a : C.Piece) :
    CountableIndex (C.restrict a).Piece := by
  let cut (v : C.Piece) : (C.restrict a).Piece := ⟨inter a.region v.region,
    C.space.inter_clopen a.cl v.cl,fun _ => And.left⟩
  obtain ⟨g,hg⟩ := h
  refine ⟨fun n => cut (g n),fun v => ?_⟩
  obtain ⟨n,en⟩ := hg (extendPiece a v)
  exact ⟨n,(congrArg cut en).trans (Chart.Piece.ext (fun x => ⟨And.right,fun vx => ⟨v.sub x vx,vx⟩⟩))⟩

variable (t : L → DoubleTrace) (tz : t 0=.identity) (ta : ∀ x y,t (x+y)=DoubleTrace.plus (t x) (t y))

theorem restrict_rank (a : C.Piece) {x} (ax : a.region x) :
    ((μ.restrict a).heightValuation t tz ta).rank x=(μ.heightValuation t tz ta).rank x := by
  let V := μ.heightValuation t tz ta
  let W := (μ.restrict a).heightValuation t tz ta
  apply Height.ext; intro k
  erw [W.rank_bound,V.rank_bound]
  constructor
  · rintro ⟨u,ux,b⟩
    exact ⟨extendPiece a u,ux,b⟩
  · rintro ⟨u,ux,b⟩
    let v : (C.restrict a).Piece := ⟨inter a.region u.region,C.space.inter_clopen a.cl u.cl,fun _ => And.left⟩
    refine ⟨v,⟨ax,ux⟩,?_⟩
    change Height.AtMost (V.height (extendPiece a v)) k
    exact (V.height_bound_iff _ _).mpr (fun p vp => (V.height_bound_iff u _).mp b p vp.2)

end Measure

namespace MeasuredBlock
variable {K : Space} {L : Type} [Add L] [Zero L] (μ : Measure K.wholeChart L)
variable (t : L → DoubleTrace) (tz : t 0=.identity) (ta : ∀ x y,t (x+y)=DoubleTrace.plus (t x) (t y))
variable (R : Attach.Realization K (μ.heightValuation t tz ta).rank)

def footprint (u : R.X.wholeChart.Piece) : K.wholeChart.Piece :=
  K.asPiece ⟨fun x => u.region (R.includeCore x),R.preimage_clopen _ u.cl⟩

private noncomputable def recover {u : R.X.wholeChart.Piece} (p : (R.X.wholeChart.restrict u).KernelPt) :
    (K.wholeChart.restrict (footprint μ t tz ta R u)).Pt := by
  let q : R.X.wholeChart.KernelPt := ⟨p.val,trivial,p.property.2⟩
  exact ⟨R.recover q,show u.region (R.includeCore (R.recover q)) from (R.include_recover q).symm ▸ p.property.1⟩

private def core {u : R.X.wholeChart.Piece} (p : (K.wholeChart.restrict (footprint μ t tz ta R u)).Pt) :
    (R.X.wholeChart.restrict u).KernelPt :=
  ⟨R.includeCore p.val,p.property,(R.kernelPt p.val).property.2⟩

private theorem core_recover {u : R.X.wholeChart.Piece} (p : (R.X.wholeChart.restrict u).KernelPt) :
    R.includeCore (recover μ t tz ta R p).val=p.val := R.include_recover ⟨p.val,trivial,p.property.2⟩

/-- A clopen of the represented space has ranked kernel the corresponding
measured clopen of the originally prescribed perfect kernel. -/
noncomputable def localView (u : R.X.wholeChart.Piece) :
    RankedHomeo (R.X.wholeChart.restrict u).rankedKernel
      ((K.wholeChart.restrict (footprint μ t tz ta R u)).rankedPoints
        ((μ.restrict (footprint μ t tz ta R u)).heightValuation t tz ta).rank) where
  toFun := recover μ t tz ta R
  invFun := core μ t tz ta R
  left p := Subtype.ext (core_recover μ t tz ta R p)
  right p := Subtype.ext (R.recover_include p.val)
  image a := by
    let b : (K.wholeChart.restrict (footprint μ t tz ta R u)).Piece :=
      ⟨fun x => a.region (R.includeCore x),R.preimage_clopen _ a.cl,fun x ax => a.sub _ ax⟩
    exact ⟨b,fun p => Iff.of_eq (congrArg a.region (core_recover μ t tz ta R p).symm)⟩
  preimage b := by
    obtain ⟨v,hv,eq⟩ := R.extend_clopen b.region b.cl
    let a : (R.X.wholeChart.restrict u).Piece :=
      ⟨inter u.region v,R.X.inter_clopen u.cl hv,fun _ => And.left⟩
    exact ⟨a,fun p => ⟨fun bp => ⟨p.property,(eq _).mpr bp⟩,fun h => (eq _).mp h.2⟩⟩
  rank_eq p := by
    let q := recover μ t tz ta R p
    have h := R.rank_eq q.val
    rw [show R.includeCore q.val=p.val from core_recover μ t tz ta R p] at h
    exact (KernelMap.piece_rank u p.property.1).trans
      (h.trans (μ.restrict_rank t tz ta _ q.property).symm)

end MeasuredBlock
end FaithfulBorel.RigidKetonen.PierceStone

namespace FaithfulBorel.RigidKetonen.PierceStone.MeasuredBlock

variable {L : Type} [Add L] [Zero L]

structure System (L : Type) [Add L] [Zero L] (t : L → DoubleTrace) (tz : t 0=.identity)
    (ta : ∀ x y,t (x+y)=DoubleTrace.plus (t x) (t y)) where
  K : L → Space
  count : ∀ i, CountableIndex (Attach.Clopens (K i))
  perfect : ∀ i, Attach.NoIsolated (K i)
  μ : ∀ i, Measure (K i).wholeChart L
  splits : ∀ i, (μ i).Splits
  total : ∀ i, (μ i).label (K i).wholeChart.full=i
  R : ∀ i, Attach.Realization (K i) ((μ i).heightValuation t tz ta).rank
  height : ∀ i, (R i).X.nu (fun _ => True)=DoubleTrace.height (t i)

namespace System
variable {t : L → DoubleTrace} {tz : t 0=.identity} {ta : ∀ x y,t (x+y)=DoubleTrace.plus (t x) (t y)}
variable (S : System L t tz ta)
abbrev chart (i : L) := (S.R i).X.wholeChart
abbrev foot {i : L} (u : (S.chart i).Piece) := footprint (S.μ i) t tz ta (S.R i) u
def value {i : L} (u : (S.chart i).Piece) := (S.μ i).label (S.foot u)

theorem count_chart (i) : CountableIndex (S.chart i).Piece := (S.R i).X.countableWhole (S.R i).countable
theorem value_full (i) : S.value (S.chart i).full=i := S.total i

theorem zero_empty (p) : ¬(S.chart 0).support p := by
  intro h
  have size := S.height 0
  rw [tz,DoubleTrace.height_identity] at size
  have bound : Height.AtMost ((S.R 0).X.nu (fun _ => True)) 0 := size.symm ▸ Nat.le_refl _
  have kp := ((S.R 0).X.nu_bound _ _).mp bound p trivial trivial
  obtain ⟨x,_⟩ := ((S.R 0).kernel_iff p).mp kp
  exact ((S.μ 0).zero_iff _).mp (S.total 0) x trivial

def Recovery (L : Type) [Add L] [Zero L] (t : L → DoubleTrace) (tz : t 0=.identity)
    (ta : ∀ x y,t (x+y)=DoubleTrace.plus (t x) (t y)) : Prop :=
  ∀ {C D : Chart} (μ : Measure C L) (ν : Measure D L), μ.Splits → ν.Splits →
    ∀ e : Collapse.Iso C.algebra D.algebra,
      (∀ p : C.Pt, (μ.heightValuation t tz ta).rank p.val=(ν.heightValuation t tz ta).rank (Chart.pointMap e p).val) →
      μ.label C.full=ν.label D.full

/-- Equal measures on two kernel clopens induce a ranked homeomorphism of
the kernels of their ambient pieces, including nonuniform ambient pieces. -/
theorem kernels_of_value {i j} (a : (S.chart i).Piece) (b : (S.chart j).Piece)
    (h : S.value a=S.value b) : Nonempty (KernelMap ((S.chart i).restrict a) ((S.chart j).restrict b)) := by
  let μ := (S.μ i).restrict (S.foot a)
  let ν := (S.μ j).restrict (S.foot b)
  obtain ⟨e,keep⟩ := μ.isomorphic ν ((S.μ i).restrict_splits (S.splits i) _)
    ((S.μ j).restrict_splits (S.splits j) _)
    (Measure.countable_restrict ((S.K i).countableWhole (S.count i)) _)
    (Measure.countable_restrict ((S.K j).countableWhole (S.count j)) _) h
  let ranks := (μ.heightValuation t tz ta).rank_iso (ν.heightValuation t tz ta) e
    (fun u => congrArg (fun l => DoubleTrace.height (t l)) (keep u))
  let A := localView (S.μ i) t tz ta (S.R i) a
  let B := localView (S.μ j) t tz ta (S.R j) b
  exact ⟨((A.trans (RankedHomeo.ofIso e ranks)).trans B.symm).toKernel⟩

theorem value_of_kernels (recover : Recovery L t tz ta) {i j} {a : (S.chart i).Piece} {b : (S.chart j).Piece}
    (k : KernelMap ((S.chart i).restrict a) ((S.chart j).restrict b)) : S.value a=S.value b := by
  let A := localView (S.μ i) t tz ta (S.R i) a
  let B := localView (S.μ j) t tz ta (S.R j) b
  obtain ⟨e,ranks⟩ := ((A.symm.trans (RankedHomeo.ofKernel k)).trans B).exists_iso
  exact recover _ _ ((S.μ i).restrict_splits (S.splits i) _) ((S.μ j).restrict_splits (S.splits j) _) e ranks

private def identityKernel (C : Chart) : KernelMap C C :=
  ⟨id,id,fun _ => rfl,fun _ => rfl,fun a => ⟨a,fun _ => Iff.rfl⟩,fun a => ⟨a,fun _ => Iff.rfl⟩,fun _ => rfl⟩

private theorem uniform_parts (i j : L) :
    ∃ a b : (S.chart (i+j)).Piece, Vaught.Partition (S.chart (i+j)).full a b ∧
      S.value a=i ∧ S.value b=j ∧
      (S.chart (i+j)).space.nu a.region=(S.chart (i+j)).space.lambda a.region ∧
      (S.chart (i+j)).space.nu b.region=(S.chart (i+j)).space.lambda b.region := by
  let s := i+j
  let C := S.chart s
  let M := S.μ s
  let R := S.R s
  obtain ⟨l,r,P,lh,rh⟩ := S.splits s (S.K s).wholeChart.full i j (S.total s).symm
  obtain ⟨z,cl,hz⟩ := R.extend_clopen l.region l.cl
  let a : C.Piece := ⟨z,cl,fun _ _ => trivial⟩
  have Q : Vaught.Partition C.full a (C.neg a) := by
    refine ⟨fun x => ⟨fun _ => ?_,fun _ => trivial⟩,fun _ h k => k.2 h⟩
    by_cases ax : a.region x
    · exact .inl ax
    · exact .inr ⟨trivial,ax⟩
  let I := identityKernel C
  obtain ⟨a',b',P',h₁,h₂,ha,hb⟩ := I.transfer_uniform I.tracks_full R.uniform Q
  have aa : S.foot a'=l := Chart.Piece.ext (fun x =>
    (h₁ (R.kernelPt x)).symm.trans (hz x))
  have bb : S.foot b'=r := by
    apply Chart.Piece.ext; intro x
    refine (h₂ (R.kernelPt x)).symm.trans ⟨fun h => ?_,fun rx => ?_⟩
    · exact ((P.cover x).mp trivial).elim (fun lx => (h.2 ((hz x).mpr lx)).elim) id
    · exact ⟨trivial,fun ax => P.disjoint x ((hz x).mp ax) rx⟩
  exact ⟨a',b',P',(congrArg M.label aa).trans lh,(congrArg M.label bb).trans rh,ha,hb⟩

/-- The algebra assigned to a sum is the product of the algebras assigned to
its two summands. A measured partition is lifted to a uniform clopen partition. -/
theorem product (i j : L) : Isomorphic (Times (S.chart i).algebra (S.chart j).algebra) (S.chart (i+j)).algebra := by
  obtain ⟨a,b,P,ha,hb,ua,ub⟩ := S.uniform_parts i j
  obtain ⟨ka⟩ := S.kernels_of_value (S.chart i).full a ((S.value_full i).trans ha.symm)
  obtain ⟨kb⟩ := S.kernels_of_value (S.chart j).full b ((S.value_full j).trans hb.symm)
  have ia := UniformClassification.isomorphic ka (S.count_chart i) (Measure.countable_restrict (S.count_chart _) a)
    (S.R i).uniform ua
  have ib := UniformClassification.isomorphic kb (S.count_chart j) (Measure.countable_restrict (S.count_chart _) b)
    (S.R j).uniform ub
  exact (ia.prod ib).trans ⟨((S.chart _).partitionIso a b P.disjoint (fun x => (P.cover x).mp)).symm⟩

end System
end FaithfulBorel.RigidKetonen.PierceStone.MeasuredBlock

namespace FaithfulBorel.RigidKetonen.PierceStone.Chart

private def swapFactors (X Y : Structure) : Collapse.Iso (Times X Y) (Times Y X) where
  toFun := Prod.swap
  invFun := Prod.swap
  left _ := rfl
  right _ := rfl
  le_iff _ _ := and_comm
  bot := rfl
  top := rfl

/-- The two central elements of a product give disjoint complementary
clopens, whose relative algebras recover the original two factors. -/
theorem product_parts {X Y : Structure} {C : Chart} (e : Collapse.Iso (Times X Y) C.algebra) :
    ∃ l r : C.Piece, Vaught.Partition C.full l r ∧
      Isomorphic X (C.restrict l).algebra ∧ Isomorphic Y (C.restrict r).algebra := by
  let l := e.toFun (X.top,Y.bot)
  let r := e.toFun (X.bot,Y.top)
  let z := C.join l r
  let v := C.meet l r
  have aboveL : (Times X Y).le (X.top,Y.bot) (e.invFun z) := by
    apply (e.le_iff _ _).mpr; erw [e.right]; exact fun _ => Or.inl
  have aboveR : (Times X Y).le (X.bot,Y.top) (e.invFun z) := by
    apply (e.le_iff _ _).mpr; erw [e.right]; exact fun _ => Or.inr
  have belowL : (Times X Y).le (e.invFun v) (X.top,Y.bot) := by
    apply (e.le_iff _ _).mpr; erw [e.right]; exact fun _ => And.left
  have belowR : (Times X Y).le (e.invFun v) (X.bot,Y.top) := by
    apply (e.le_iff _ _).mpr; erw [e.right]; exact fun _ => And.right
  have top := (e.le_iff (X.top,Y.top) (e.invFun z)).mp ⟨aboveL.1,aboveR.2⟩
  have bot := (e.le_iff (e.invFun v) (X.bot,Y.bot)).mp ⟨belowR.1,belowL.2⟩
  erw [e.right,show e.toFun (X.top,Y.top)=C.full from e.top] at top
  erw [e.right,show e.toFun (X.bot,Y.bot)=C.empty from e.bot] at bot
  exact ⟨l,r,⟨fun p => ⟨top p,z.sub p⟩,fun p hl hr => bot p ⟨hl,hr⟩⟩,
    ⟨firstFactor e⟩,⟨firstFactor ((swapFactors Y X).trans e)⟩⟩

private def onePointOrder : Structure where
  carrier := Unit
  le _ _ := True
  bot := ()
  top := ()

private theorem product_one (B : Structure) : Isomorphic (Times B onePointOrder) B :=
  ⟨{ toFun := Prod.fst
     invFun := fun b => (b,())
     left := fun _ => rfl
     right := fun _ => rfl
     le_iff := fun _ _ => ⟨And.left,fun h => ⟨h,trivial⟩⟩
     bot := rfl
     top := rfl }⟩

private theorem exchange_middle (A B D E : Structure) :
    Isomorphic (Times (Times A B) (Times D E)) (Times (Times A D) (Times B E)) :=
  (prodAssoc A B (Times D E)).trans
    (((Isomorphic.refl A).prod ((prodAssoc B D E).symm.trans
      (((prodComm B D).prod (Isomorphic.refl E)).trans (prodAssoc D B E)))).trans
      (prodAssoc A D (Times B E)).symm)

/-- The closure of the given blocks under isomorphisms, finite products,
and direct factors consists of algebras represented by a clopen in a
single block. The complementary factor is retained through the induction. -/
theorem factor_as_piece {L : Type} [Add L] (c : L → Chart)
    (prod : ∀ i j, Isomorphic (Times (c i).algebra (c j).algebra) (c (i+j)).algebra)
    {B} (h : ClopenFactor (fun i => (c i).algebra) B) :
    ∃ i, ∃ u : (c i).Piece, Isomorphic B ((c i).restrict u).algebra := by
  have factor {A : Structure} (d : ClopenFactor (fun i => (c i).algebra) A) :
      ∃ i : L, ∃ E : Structure, Isomorphic (Times A E) (c i).algebra := by
    induction d with
    | whole i => exact ⟨i,onePointOrder,product_one _⟩
    | congr _ iso ih =>
      obtain ⟨i,E,existing⟩ := ih
      exact ⟨i,E,(iso.symm.prod (Isomorphic.refl E)).trans existing⟩
    | @prod A B _ _ l r =>
      obtain ⟨i,D,l⟩ := l
      obtain ⟨j,E,r⟩ := r
      exact ⟨i+j,Times D E,(exchange_middle A B D E).trans ((l.prod r).trans (prod i j))⟩
    | @left A B _ ih =>
      obtain ⟨i,E,existing⟩ := ih
      exact ⟨i,Times B E,(prodAssoc A B E).symm.trans existing⟩
    | @right A B _ ih =>
      obtain ⟨i,E,existing⟩ := ih
      exact ⟨i,Times A E,(prodAssoc B A E).symm.trans
        (((prodComm B A).prod (Isomorphic.refl E)).trans existing)⟩
  obtain ⟨i,E,⟨e⟩⟩ := factor h
  exact ⟨i,_,⟨firstFactor e⟩⟩

end FaithfulBorel.RigidKetonen.PierceStone.Chart

namespace FaithfulBorel.RigidKetonen.PierceStone.MeasuredBlock.System

variable {L : Type} [Add L] [Zero L] [MonoidLaws L]
variable {t : L → DoubleTrace} {tz : t 0=.identity} {ta : ∀ x y,t (x+y)=DoubleTrace.plus (t x) (t y)}
variable (S : System L t tz ta)

/-- A product or factor may have more than one presentation as a relative
clopen algebra. Its label is independent of the presentation. -/
structure PiecePresentation (B : Structure) where
  index : L
  piece : (S.chart index).Piece
  iso : Isomorphic B ((S.chart index).restrict piece).algebra

omit [MonoidLaws L] in
private theorem agrees (recover : Recovery L t tz ta) {B D}
    (P : S.PiecePresentation B) (Q : S.PiecePresentation D) (h : Isomorphic B D) :
    S.value P.piece=S.value Q.piece := by
  obtain ⟨e⟩ := P.iso.symm.trans (h.trans Q.iso)
  exact S.value_of_kernels recover (KernelMap.ofIso e)

omit [MonoidLaws L] in
private theorem empty_value {C : Chart} (P : S.PiecePresentation C.algebra)
    (empty : ∀ x, C.support x → ¬ C.space.kernel x) : S.value P.piece=0 := by
  let e := Classical.choice P.iso
  let k := KernelMap.ofIso e
  apply ((S.μ P.index).zero_iff _).mpr
  intro x hx
  let p : ((S.chart P.index).restrict P.piece).KernelPt :=
    ⟨(S.R P.index).includeCore x,hx,((S.R P.index).kernelPt x).property.2⟩
  let q := k.invFun p
  exact empty q.val q.property.1 q.property.2

/-- Package the measures after identifying the generated product/factor
class with relative clopens of individual blocks. -/
noncomputable def realize (recover : Recovery L t tz ta) : BlockRealization L t := by
  classical
  let factor {B : Structure} (h : ClopenFactor (fun i => (S.chart i).algebra) B) :=
    Chart.factor_as_piece S.chart S.product h
  let pres {B} (h : ClopenFactor (fun i => (S.chart i).algebra) B) : S.PiecePresentation B :=
    ⟨(factor h).choose,(factor h).choose_spec.choose,(factor h).choose_spec.choose_spec⟩
  refine {
    chart := S.chart, countable := S.count_chart, bounded := fun i => (S.R i).bounded (S.perfect i)
    zero_empty := S.zero_empty, kernel := fun h => S.value (pres h).piece
    whole_label := ?_, iso_label := fun h k e => S.agrees recover (pres h) (pres k) e
    partition_label := ?_, add_zero := MonoidLaws.add_zero, uniform := fun i => (S.R i).uniform
    full_height := ?_, equal_label_kernels := ?_, empty_kernel := fun h => S.empty_value (pres h) }
  · intro i
    let canonical : S.PiecePresentation (S.chart i).algebra := ⟨i,(S.chart i).full,Isomorphic.refl _⟩
    exact (S.agrees recover (pres (.whole i)) canonical (Isomorphic.refl _)).trans (S.value_full i)
  · intro X Y h
    let P := pres h
    let C := (S.chart P.index).restrict P.piece
    obtain ⟨l,r,Q,li,ri⟩ := Chart.product_parts (C:=C) (Classical.choice P.iso)
    let A : S.PiecePresentation X := ⟨P.index,Measure.extendPiece P.piece l,li⟩
    let B : S.PiecePresentation Y := ⟨P.index,Measure.extendPiece P.piece r,ri⟩
    have lp := S.agrees recover (pres h.left) A (Isomorphic.refl _)
    have rp := S.agrees recover (pres h.right) B (Isomorphic.refl _)
    have q : Vaught.Partition (S.foot P.piece) (S.foot A.piece) (S.foot B.piece) :=
      ⟨fun x => Q.cover ((S.R P.index).includeCore x),fun x => Q.disjoint ((S.R P.index).includeCore x)⟩
    exact ((congrArg (fun l => l+S.value (pres h.right).piece) lp).trans
      (congrArg (fun r => S.value A.piece+r) rp)).trans ((S.μ P.index).add q)
  · intro i hi
    exact (S.height i).trans ((congrArg DoubleTrace.height hi).trans DoubleTrace.height_full)
  · intro C D c d _ _ same
    let P := pres c
    let Q := pres d
    obtain ⟨mid⟩ := S.kernels_of_value P.piece Q.piece same
    let left := RankedHomeo.ofKernel (KernelMap.ofIso (Classical.choice P.iso))
    let right := RankedHomeo.ofKernel (KernelMap.ofIso (Classical.choice Q.iso.symm))
    exact ⟨((left.trans (RankedHomeo.ofKernel mid)).trans right).toKernel⟩

end FaithfulBorel.RigidKetonen.PierceStone.MeasuredBlock.System

namespace FaithfulBorel.RigidKetonen.PierceStone.MeasuredBlock

/-- Realize a family of splitting measures on perfect Stone kernels as
ranked Boolean blocks. For label zero the hypotheses force the kernel and
the represented Stone space to be empty. -/
noncomputable def ofMeasures {L : Type} [Add L] [Zero L] [MonoidLaws L] (t : L → DoubleTrace)
    (tz : t 0=.identity) (ta : ∀ x y,t (x+y)=DoubleTrace.plus (t x) (t y))
    (K : L → Space) (count : ∀ l, CountableIndex (Attach.Clopens (K l)))
    (perfect : ∀ l, Attach.NoIsolated (K l)) (μ : ∀ l, Measure (K l).wholeChart L)
    (splits : ∀ l, (μ l).Splits) (total : ∀ l, (μ l).label (K l).wholeChart.full=l)
    (recover : System.Recovery L t tz ta) : BlockRealization L t := by
  let witness (l) := (μ l).uniform_space t tz ta (count l) (perfect l)
  let S : System L t tz ta := {
    K := K, count := count, perfect := perfect, μ := μ, splits := splits, total := total
    R := fun l => (witness l).choose
    height := fun l => (witness l).choose_spec.2.trans (congrArg (fun a => DoubleTrace.height (t a)) (total l)) }
  exact S.realize recover

end FaithfulBorel.RigidKetonen.PierceStone.MeasuredBlock

namespace FaithfulBorel.RigidKetonen

/-- The canonical measured kernels give all of the ranked Boolean blocks
required for a saturated Pierce model. -/
noncomputable def PierceSubmodels.Saturated.booleanBlocks {S : CountableMonoid}
    (T : PierceSubmodels.Saturated S) : PierceStone.BlockRealization T.labels.Upper T.labels.trace :=
  let F := T.measured_kernels
  PierceStone.MeasuredBlock.ofMeasures T.labels.trace T.trace_zero T.trace_add F.K F.countable F.perfect
    F.measure F.splits F.total (fun μ ν hμ hν e ranks => T.local_label_invariant μ ν hμ hν e ranks)

/-- The modified Basic Lemma constructs the terminal model, and its actual
splitting measures construct the chart realization. -/
theorem saturatedPierceInputs : SaturatedPierceInputs := by
  intro S special _
  obtain ⟨T⟩ := PierceSubmodels.StageUnion.saturated_seed S special
  exact ⟨T,⟨T.booleanBlocks⟩⟩

/-- The rigid Ketonen theorem. Every countable conical commutative monoid
admits a separating family of countable Boolean algebras with the product
and direct-factor properties in the manuscript, including zero indices. -/
theorem rigidKetonen : Statement := rigidKetonen_of_saturated saturatedPierceInputs

/-- The theorem specialized to the interface used by the graph reduction. -/
theorem reductionInterface : KetonenInterface.RigidKetonen := toInterface rigidKetonen

end FaithfulBorel.RigidKetonen
end

/-! ## Source module NativeSubmissionSpec -/
section
/-!
# A faithful Borel reduction from countable graphs to Boolean algebras

Both kinds of structures have underlying set `Nat`. Their Borel sets are
generated by the adjacency and order tests on pairs of labels, respectively.
This file states the challenge using only the Lean prelude.
-/

namespace BooleanAlgebraSubmission

abbrev Table := Nat → Nat → Prop

/-- A symmetric, irreflexive adjacency relation. -/
abbrev GraphCode := { r : Table // (∀ i j, r i j → r j i) ∧ (∀ i, ¬r i i) }

def IsMeet (r : Table) (a b m : Nat) : Prop := ∀ t, r t m ↔ r t a ∧ r t b
def IsJoin (r : Table) (a b j : Nat) : Prop := ∀ t, r j t ↔ r a t ∧ r b t

/-- The order-theoretic characterization of a Boolean algebra. The bounds
are shared by all complements, and meet distributes over join. -/
def IsBooleanOrder (r : Table) : Prop :=
  (∀ a, r a a) ∧
  (∀ a b, r a b → r b a → a=b) ∧
  (∀ a b c, r a b → r b c → r a c) ∧
  (∀ a b, ∃ m, IsMeet r a b m) ∧
  (∀ a b, ∃ j, IsJoin r a b j) ∧
  (∃ z u, (∀ a, r z a) ∧ (∀ a, r a u) ∧
    ∀ a, ∃ b, IsMeet r a b z ∧ IsJoin r a b u) ∧
  (∀ a b c j m u v, IsJoin r b c j → IsMeet r a j m →
    IsMeet r a b u → IsMeet r a c v → IsJoin r u v m)

abbrev BooleanAlgebraCode := { r : Table // IsBooleanOrder r }

/-- A permutation of the labels preserves and reflects the indicated table. -/
def Isomorphic (r s : Table) : Prop :=
  ∃ f g : Nat → Nat, (∀ i, g (f i)=i) ∧ (∀ j, f (g j)=j) ∧
    ∀ i j, r i j ↔ s (f i) (f j)

abbrev GraphIsomorphic (G H : GraphCode) := Isomorphic G.val H.val
abbrev AlgebraIsomorphic (A B : BooleanAlgebraCode) := Isomorphic A.val B.val

/-- Membership in the sigma-algebra generated by the individual table
entries. A predicate is Borel if it belongs to every sigma-algebra that
contains all these coordinate tests. -/
def Borel {X : Type} (table : X → Table) (p : X → Prop) : Prop :=
  ∀ S : (X → Prop) → Prop, S (fun _ => True) →
    (∀ {q}, S q → S (fun x => ¬q x)) →
    (∀ q : Nat → X → Prop, (∀ n,S (q n)) → S (fun x => ∃ n,q n x)) →
    (∀ i j, S (fun x => table x i j)) → S p

abbrev BorelGraph := Borel (fun G : GraphCode => G.val)
abbrev BorelAlgebra := Borel (fun A : BooleanAlgebraCode => A.val)

def BorelMap (F : GraphCode → BooleanAlgebraCode) : Prop :=
  ∀ p, BorelAlgebra p → BorelGraph (fun G => p (F G))

def IsoInvariant (S : GraphCode → Prop) : Prop :=
  ∀ ⦃G H⦄, S G → GraphIsomorphic G H → S H

def saturatedImage (F : GraphCode → BooleanAlgebraCode) (S : GraphCode → Prop)
    (B : BooleanAlgebraCode) : Prop := ∃ G, S G ∧ AlgebraIsomorphic (F G) B

/-- A Borel map must preserve and reflect isomorphism. For every
isomorphism-invariant Borel class of graphs, the full isomorphism
saturation of its image must also be Borel. -/
def Statement : Prop :=
  ∃ F : GraphCode → BooleanAlgebraCode, BorelMap F ∧
    (∀ G H, GraphIsomorphic G H ↔ AlgebraIsomorphic (F G) (F H)) ∧
    ∀ S, BorelGraph S → IsoInvariant S → BorelAlgebra (saturatedImage F S)

end BooleanAlgebraSubmission
end

/-! ## Source module NativeChallengeBridge -/
section
namespace FaithfulBorel.NativeBridge

open BooleanAlgebraSubmission

def graphCode (G : Graph) : GraphCode := ⟨G.adj,fun _ _ h => G.symm h,G.loopless⟩
def graph (G : GraphCode) : Graph := ⟨G.val,fun {x y} => G.property.1 x y,G.property.2⟩

def algebraCode (B : BACode) : BooleanAlgebraCode :=
  ⟨B.le,B.boolean.refl,B.boolean.antisymm,B.boolean.trans,B.boolean.meets,
    B.boolean.joins,B.boolean.bounds_complements,B.boolean.distrib⟩
def algebra (B : BooleanAlgebraCode) : BACode :=
  ⟨B.val,B.property.1,B.property.2.1,B.property.2.2.1,B.property.2.2.2.1,
    B.property.2.2.2.2.1,B.property.2.2.2.2.2.1,B.property.2.2.2.2.2.2⟩

private theorem borel_transport {X Y : Type} (c : X → Y) (d : Y → X) (cd : ∀ y,c (d y)=y)
    (row : X → Table) (table : Y → Table) (rc : ∀ x,table (c x)=row x) (rd : ∀ y,row (d y)=table y)
    (p : Y → Prop) : Borel table p ↔
    (SigmaSpace.generated (fun q => ∃ i j, q=fun x => row x i j)).measurable (fun x => p (c x)) := by
  let T := SigmaSpace.generated (fun q => ∃ i j, q=fun x => row x i j)
  constructor
  · intro hp
    apply hp (fun u => T.measurable (fun x => u (c x))) T.all (fun h => T.compl h) (fun _ h => T.union h)
    intro i j
    exact T.congr (SigmaSpace.ofAtom ⟨i,j,rfl⟩)
      (fun x => Iff.of_eq (congrArg (fun z : Table => z i j) (rc x).symm))
  · intro hp S whole neg unions atoms
    let U : SigmaSpace X := {
      measurable := fun q => S (fun y => q (d y)), all := whole
      compl := fun h => neg h, union := fun h => unions _ h }
    have h := hp U (fun _ ⟨i,j,e⟩ => by
      subst e
      change S (fun y => row (d y) i j)
      simpa only [rd] using atoms i j)
    change S (fun y => p (c (d y))) at h
    simpa only [cd] using h

theorem graph_borel (p : GraphCode → Prop) :
    BorelGraph p ↔ graphSpace.measurable (fun x => p (graphCode x)) :=
  borel_transport graphCode graph (fun _ => rfl) Graph.adj Subtype.val (fun _ => rfl) (fun _ => rfl) p

theorem algebra_borel (p : BooleanAlgebraCode → Prop) :
    BorelAlgebra p ↔ baSpace.measurable (fun x => p (algebraCode x)) :=
  borel_transport algebraCode algebra (fun _ => rfl) BACode.le Subtype.val (fun _ => rfl) (fun _ => rfl) p

theorem graph_iso (G H : Graph) : GraphIsomorphic (graphCode G) (graphCode H) ↔ GraphEq G H :=
  ⟨fun ⟨f,g,l,r,a⟩ => ⟨⟨f,g,l,r,a⟩⟩,fun ⟨e⟩ => ⟨e.toFun,e.invFun,e.left_inv,e.right_inv,e.map_adj⟩⟩

theorem algebra_iso (A B : BACode) : AlgebraIsomorphic (algebraCode A) (algebraCode B) ↔ BAEq A B :=
  ⟨fun ⟨f,g,l,r,a⟩ => ⟨⟨f,g,l,r,a⟩⟩,fun ⟨e⟩ => ⟨e.f,e.g,e.left_inv,e.right_inv,e.order_iff⟩⟩

end FaithfulBorel.NativeBridge

namespace FaithfulBorel
open NativeBridge

/-- All three obligations in the native challenge follow for the same map.
Analytic separation upgrades its full-range condition to every invariant
Borel class of graphs. -/
theorem nativeChallenge_of_reduction {F : Graph → BACode}
    (hF : IsFaithfulReduction graphSpace baSpace GraphEq BAEq F) (sep : ProjectionSeparation) :
    BooleanAlgebraSubmission.Statement := by
  let f := fun G => algebraCode (F (graph G))
  refine ⟨f,?_,?_,?_⟩
  · intro p hp
    exact (graph_borel _).mpr (hF.borel _ ((algebra_borel p).mp hp))
  · intro G H
    exact (graph_iso (graph G) (graph H)).trans
      ((hF.iso_iff _ _).trans (algebra_iso _ _).symm)
  · intro S borel inv
    have h := saturated_subclass_measurable sep hF ((graph_borel S).mp borel)
      (fun G H iso hg => inv hg ((graph_iso G H).mpr iso))
    apply (algebra_borel _).mpr
    apply baSpace.congr h
    intro B
    constructor
    · rintro ⟨G,sg,iso⟩
      exact ⟨graphCode G,sg,(algebra_iso _ _).mpr iso⟩
    · rintro ⟨G,sg,iso⟩
      exact ⟨graph G,sg,(algebra_iso _ _).mp iso⟩

end FaithfulBorel
end

/-! ## Source module BorelSeparationBase -/
section
namespace FaithfulBorel.BorelSeparation

abbrev Seq := Nat → Nat

def sequenceSpace : SigmaSpace Seq :=
  SigmaSpace.generated (fun p => ∃ i j : Nat, p = fun x : Seq => x i=j)

def pairSpace : SigmaSpace (Seq × Seq) :=
  SigmaSpace.generated (fun p => (∃ i j : Nat, p = fun z : Seq × Seq => z.1 i=j) ∨
    (∃ i j : Nat, p = fun z : Seq × Seq => z.2 i=j))

theorem coordinate (i j : Nat) : sequenceSpace.measurable (fun x => x i=j) :=
  SigmaSpace.ofAtom ⟨i,j,rfl⟩

theorem firstCoordinate (i j : Nat) : pairSpace.measurable (fun z => z.1 i=j) :=
  SigmaSpace.ofAtom (Or.inl ⟨i,j,rfl⟩)

theorem secondCoordinate (i j : Nat) : pairSpace.measurable (fun z => z.2 i=j) :=
  SigmaSpace.ofAtom (Or.inr ⟨i,j,rfl⟩)

end FaithfulBorel.BorelSeparation
end

/-! ## Source module BorelWitnessCoding -/
section
/-! Baire parametrizations of the spaces from the separation argument.
The first sequence codes the target order. The second interleaves an
adjacency table with the two functions witnessing an isomorphism. -/
namespace FaithfulBorel.WitnessCoding
open BorelSeparation

private abbrev pair := RigidKetonen.SpecialSplit.pairCode
private noncomputable def readPair (k : Nat) : Nat × Nat := by
  classical exact if h : ∃ p : Nat × Nat, pair p.1 p.2=k then h.choose else (0,0)

private theorem read_pair (i j : Nat) : readPair (pair i j)=(i,j) := by
  have yes : ∃ p : Nat × Nat, pair p.1 p.2=pair i j := ⟨(i,j),rfl⟩
  simp only [readPair,dite_eq_left yes]
  obtain ⟨h,k⟩ := RigidKetonen.SpecialSplit.pairCode_injective yes.choose_spec
  exact Prod.ext h k

private def table (x : Seq) : OrderTable := fun i j => x (pair i j)=1

private theorem measurable_valid : sequenceSpace.measurable (fun x => BooleanOrder (table x)) := by
  let S := sequenceSpace
  have r (a b : Nat) : S.measurable (fun x => table x a b) := coordinate _ _
  have m (a b c : Nat) : S.measurable (fun x => IsMeet (table x) a b c) :=
    S.allNat (fun i => S.iffSet (r _ _) (S.inter (r _ _) (r _ _)))
  have j (a b c : Nat) : S.measurable (fun x => IsJoin (table x) a b c) :=
    S.allNat (fun i => S.iffSet (r _ _) (S.inter (r _ _) (r _ _)))
  have expand (x : Seq) : BooleanOrder (table x) ↔
      (∀ a, table x a a) ∧
      (∀ a b, table x a b → table x b a → a=b) ∧
      (∀ a b c, table x a b → table x b c → table x a c) ∧
      (∀ a b, ∃ c, IsMeet (table x) a b c) ∧
      (∀ a b, ∃ c, IsJoin (table x) a b c) ∧
      (∃ z u, (∀ a, table x z a) ∧ (∀ a, table x a u) ∧
        ∀ a, ∃ b, IsMeet (table x) a b z ∧ IsJoin (table x) a b u) ∧
      ∀ a b c v w y z, IsJoin (table x) b c v → IsMeet (table x) a v w →
        IsMeet (table x) a b y → IsMeet (table x) a c z → IsJoin (table x) y z w := by
    constructor
    · exact fun h => ⟨h.refl,h.antisymm,h.trans,h.meets,h.joins,h.bounds_complements,h.distrib⟩
    · rintro ⟨a,b,c,d,e,f,g⟩
      exact ⟨a,b,c,d,e,f,g⟩
  apply S.congr _ (fun x => (expand x).symm)
  exact S.inter (S.allNat (fun a => r a a)) (S.inter
    (S.allNat (fun a => S.allNat (fun b => S.imp (r _ _) (S.imp (r _ _) (S.const (a=b)))))) (S.inter
    (S.allNat (fun _ => S.allNat (fun _ => S.allNat (fun _ => S.imp (r _ _) (S.imp (r _ _) (r _ _)))))) (S.inter
    (S.allNat (fun a => S.allNat (fun b => S.union (m a b)))) (S.inter
    (S.allNat (fun a => S.allNat (fun b => S.union (j a b)))) (S.inter
    (S.union (fun z => S.union (fun u => S.inter (S.allNat (r z)) (S.inter (S.allNat (fun a => r a u))
      (S.allNat (fun a => S.union (fun b => S.inter (m a b z) (j a b u))))))))
    (S.allNat (fun _ => S.allNat (fun _ => S.allNat (fun _ => S.allNat (fun _ => S.allNat (fun _ =>
      S.allNat (fun _ => S.allNat (fun _ => S.imp (j _ _ _) (S.imp (m _ _ _)
          (S.imp (m _ _ _) (S.imp (m _ _ _) (j _ _ _)))))))))))))))))

private noncomputable def encode (A : BACode) : Seq := by
  classical exact fun k => if A.le (readPair k).1 (readPair k).2 then 1 else 0

private theorem table_encode (A : BACode) : table (encode A)=A.le := by
  classical
  funext i j
  simp [table,encode,read_pair]

private theorem measurable_encode : SigmaSpace.Map baSpace sequenceSpace encode := by
  apply baSpace.map_generated
  rintro _ ⟨i,j,rfl⟩
  classical
  let p (A : BACode) := A.le (readPair i).1 (readPair i).2
  have hp : baSpace.measurable p := measurable_order _ _
  have split := baSpace.inter (baSpace.imp hp (baSpace.const (1=j)))
    (baSpace.imp (baSpace.compl hp) (baSpace.const (0=j)))
  apply baSpace.congr split
  intro A
  change (p A → 1=j) ∧ (¬p A → 0=j) ↔ (if p A then 1 else 0)=j
  by_cases h : p A <;> simp [h]

private noncomputable def decode (fallback : BACode) (x : Seq) : BACode := by
  classical exact if h : BooleanOrder (table x) then ⟨table x,h⟩ else fallback

private theorem decode_encode (fallback A : BACode) : decode fallback (encode A)=A := by
  have yes : BooleanOrder (table (encode A)) := (table_encode A).symm ▸ A.boolean
  simp only [decode,dite_eq_left yes]
  cases A with
  | mk r hr => congr 1; exact table_encode _

private theorem measurable_decode (fallback : BACode) : SigmaSpace.Map sequenceSpace baSpace (decode fallback) := by
  apply sequenceSpace.map_generated
  rintro _ ⟨i,j,rfl⟩
  apply sequenceSpace.congr (sequenceSpace.inter (sequenceSpace.imp measurable_valid (coordinate (pair i j) 1))
    (sequenceSpace.imp (sequenceSpace.compl measurable_valid) (sequenceSpace.const (fallback.le i j))))
  intro x
  by_cases h : BooleanOrder (table x) <;> simp [decode,h,table]

private def graph (y : Seq) : Graph where
  adj i j := i≠j ∧ y (pair 0 (pair (min i j) (max i j)))=1
  symm := fun {i j} ⟨ne,e⟩ => ⟨Ne.symm ne,by simpa only [Nat.min_comm j i,Nat.max_comm j i] using e⟩
  loopless i h := h.1 rfl

private noncomputable def read (fallback : BACode) (v : Seq × Seq) : Witness :=
  ⟨decode fallback v.1,graph v.2,fun i => v.2 (pair 1 i),fun i => v.2 (pair 2 i)⟩

private theorem read_measurable (fallback : BACode) : SigmaSpace.Map pairSpace witnessSpace (read fallback) := by
  have fst : SigmaSpace.Map pairSpace sequenceSpace Prod.fst := by
    apply pairSpace.map_generated
    rintro _ ⟨i,j,rfl⟩
    exact firstCoordinate i j
  have g : SigmaSpace.Map pairSpace graphSpace (fun z => graph z.2) := by
    apply pairSpace.map_generated
    rintro _ ⟨i,j,rfl⟩
    exact pairSpace.inter (pairSpace.const (i≠j)) (secondCoordinate _ _)
  apply pairSpace.map_generated
  intro p h
  cases h with
  | source p hp => exact g _ hp
  | target p hp => exact fst _ (measurable_decode fallback _ hp)
  | forward i j => exact secondCoordinate _ _
  | backward i j => exact secondCoordinate _ _

private noncomputable def write (w : Witness) (k : Nat) : Nat := by
  classical
  let p := readPair k
  exact if p.1=0 then (if w.source.adj (readPair p.2).1 (readPair p.2).2 then 1 else 0)
    else if p.1=1 then w.f p.2 else w.g p.2

private theorem graph_write (w : Witness) : graph (write w)=w.source := by
  classical
  have regions : (graph (write w)).adj=w.source.adj := by
    funext i j; apply propext
    have ne : w.source.adj i j → i≠j := by rintro e rfl; exact w.source.loopless _ e
    have ordered : w.source.adj (min i j) (max i j) ↔ w.source.adj i j := by
      by_cases h : i≤j
      · rw [Nat.min_eq_left h,Nat.max_eq_right h]
      · have le := Nat.le_of_not_ge h
        rw [Nat.min_eq_right le,Nat.max_eq_left le]
        exact ⟨fun e => w.source.symm e,fun e => w.source.symm e⟩
    change (i≠j ∧ write w _=1) ↔ _
    by_cases edge : w.source.adj i j
    · simp [write,read_pair,edge,ordered.mpr edge,ne edge]
    · have none : ¬w.source.adj (min i j) (max i j) := fun h => edge (ordered.mp h)
      simp [write,read_pair,edge,none]
  have ext {G H : Graph} (eq : G.adj=H.adj) : G=H := by
    cases G; cases H; cases eq; rfl
  exact ext regions

private theorem read_write (fallback : BACode) (w : Witness) :
    read fallback (encode w.target,write w)=w := by
  have f : (fun i => write w (pair 1 i))=w.f := funext (fun i => by simp [write,read_pair])
  have g : (fun i => write w (pair 2 i))=w.g := funext (fun i => by simp [write,read_pair])
  unfold read
  rw [decode_encode,graph_write,f,g]

/-- Transfer separation of Borel projections on Baire space to the specific
graph/algebra/permutation coding used by the manuscript. -/
theorem of_baire (sep : ∀ P Q : Seq × Seq → Prop, pairSpace.measurable P → pairSpace.measurable Q →
    (∀ x y z, P (x,y) → Q (x,z) → False) → ∃ s, sequenceSpace.measurable s ∧
      (∀ x y, P (x,y) → s x) ∧ (∀ x z, Q (x,z) → ¬s x)) : ProjectionSeparation := by
  classical
  intro p q hp hq dis
  by_cases inhabited : Nonempty BACode
  · let b := Classical.choice inhabited
    obtain ⟨s,hs,pos,neg⟩ := sep (fun z => p (read b z)) (fun z => q (read b z))
      (read_measurable b _ hp) (read_measurable b _ hq) (fun x y z py qz =>
        dis (decode b x) ⟨_,py,rfl⟩ ⟨_,qz,rfl⟩)
    refine ⟨fun A => s (encode A),measurable_encode _ hs,?_,?_⟩
    · rintro _ ⟨w,hw,rfl⟩
      exact pos _ (write w) ((read_write b w).symm ▸ hw)
    · rintro _ ⟨w,hw,rfl⟩
      exact neg _ (write w) ((read_write b w).symm ▸ hw)
  · exact ⟨fun _ => True,baSpace.all,fun _ _ => trivial,fun A => False.elim (inhabited ⟨A⟩)⟩

end FaithfulBorel.WitnessCoding
end

/-! ## Source module BorelSeparationAnalytic -/
section
/-! Borel subsets of the product of two Baire spaces are projections of
closed sets. Baire space witnesses code a disjunction by their first
coordinate, and a conjunction by a countable array of witnesses. -/
namespace FaithfulBorel.BorelSeparation

def Eventually (p : Nat → Prop) := ∃ n, ∀ m, n≤m → p m
theorem Eventually.mono {p q : Nat → Prop} (h : Eventually p) (f : ∀ n, p n → q n) : Eventually q :=
  ⟨h.choose,fun n hn => f n (h.choose_spec n hn)⟩
theorem Eventually.and {p q : Nat → Prop} (h : Eventually p) (k : Eventually q) :
    Eventually (fun n => p n ∧ q n) :=
  ⟨max h.choose k.choose,fun n hn => ⟨h.choose_spec n (Nat.le_trans (Nat.le_max_left _ _) hn),
    k.choose_spec n (Nat.le_trans (Nat.le_max_right _ _) hn)⟩⟩
theorem Eventually.some {p : Nat → Prop} (h : Eventually p) : ∃ n,p n :=
  ⟨h.choose,h.choose_spec _ (Nat.le_refl _)⟩
def Converges (f : Nat → Seq) (x : Seq) := ∀ i, Eventually (fun n => f n i=x i)

def Closed3 (F : Seq → Seq → Seq → Prop) := ∀ {f g h x y w},
  Converges f x → Converges g y → Converges h w →
  Eventually (fun n => F (f n) (g n) (h n)) → F x y w

def Analytic (p : Seq × Seq → Prop) := ∃ F : Seq → Seq → Seq → Prop,
  Closed3 F ∧ ∀ x y, p (x,y) ↔ ∃ w, F x y w

private def pairIndex : Nat → Nat → Nat
  | 0,b => 2*b
  | a+1,b => 2*pairIndex a b+1

private theorem pair_injective {a b c d} (h : pairIndex a b=pairIndex c d) : a=c ∧ b=d := by
  induction a generalizing c with
  | zero => cases c <;> simp only [pairIndex] at h <;> omega
  | succ a ih =>
    cases c with
    | zero => simp only [pairIndex] at h; omega
    | succ c =>
      have h' : pairIndex a b=pairIndex c d := by simp only [pairIndex] at h; omega
      obtain ⟨rfl,rfl⟩ := ih h'
      exact ⟨rfl,rfl⟩

def row (w : Seq) (i : Nat) : Seq := fun k => w (pairIndex i k)
noncomputable def pack (w : Nat → Seq) : Seq := by
  classical
  exact fun n => if h : ∃ p : Nat × Nat, pairIndex p.1 p.2=n then w h.choose.1 h.choose.2 else 0
theorem row_pack (w : Nat → Seq) (i) : row (pack w) i=w i := by
  funext k
  have h : ∃ p : Nat × Nat, pairIndex p.1 p.2=pairIndex i k := ⟨(i,k),rfl⟩
  obtain ⟨a,b⟩ := pair_injective h.choose_spec
  simp only [row,pack,dite_eq_left h,a,b]
theorem Converges.row {f x} (h : Converges f x) (i) : Converges (fun n => row (f n) i) (row x i) :=
  fun k => h (pairIndex i k)

namespace Analytic

theorem congr {p q} (h : Analytic p) (pq : ∀ z, p z ↔ q z) : Analytic q := by
  obtain ⟨F,cl,e⟩ := h
  exact ⟨F,cl,fun x y => (pq _).symm.trans (e x y)⟩

theorem of_closed {p : Seq × Seq → Prop} (closed : Closed3 (fun x y _ => p (x,y))) : Analytic p :=
  ⟨_,closed,fun _ _ => ⟨fun h => ⟨fun _ => 0,h⟩,fun ⟨_,h⟩ => h⟩⟩

theorem union {p : Nat → Seq × Seq → Prop} (h : ∀ i, Analytic (p i)) :
    Analytic (fun z => ∃ i,p i z) := by
  classical
  let F := fun i => (h i).choose
  let H (x y w : Seq) := F (w 0) x y (fun i => w (i+1))
  refine ⟨H,?_,?_⟩
  · intro f g h' x y w fx gy hw ev
    apply (h (w 0)).choose_spec.1 fx gy (show Converges (fun n i => h' n (i+1)) (fun i => w (i+1)) from fun i => hw (i+1))
    exact (ev.and (hw 0)).mono (fun n ⟨en,eq⟩ => eq ▸ en)
  · intro x y
    constructor
    · rintro ⟨i,hit⟩
      obtain ⟨v,hv⟩ := ((h i).choose_spec.2 _ _).mp hit
      exact ⟨Nat.rec i (fun j _ => v j),hv⟩
    · rintro ⟨w,hw⟩
      exact ⟨w 0,((h _).choose_spec.2 _ _).mpr ⟨_,hw⟩⟩

theorem inter {p : Nat → Seq × Seq → Prop} (h : ∀ i, Analytic (p i)) :
    Analytic (fun z => ∀ i,p i z) := by
  classical
  let F := fun i => (h i).choose
  let H (x y w : Seq) := ∀ i,F i x y (row w i)
  refine ⟨H,?_,?_⟩
  · intro f g h' x y w fx gy hw ev i
    exact (h i).choose_spec.1 fx gy (hw.row i) (ev.mono (fun _ e => e i))
  · intro x y
    constructor
    · intro all
      have pick (i) := ((h i).choose_spec.2 _ _).mp (all i)
      refine ⟨pack (fun i => (pick i).choose),fun i => ?_⟩
      rw [row_pack]; exact (pick i).choose_spec
    · rintro ⟨w,all⟩ i
      exact ((h i).choose_spec.2 _ _).mpr ⟨_,all i⟩

end Analytic

private def biAnalytic : SigmaSpace (Seq × Seq) where
  measurable p := Analytic p ∧ Analytic (fun z => ¬p z)
  all := ⟨Analytic.of_closed (fun _ _ _ _ => trivial),
    Analytic.of_closed (fun _ _ _ ev => ev.some.choose_spec)⟩
  compl h := ⟨h.2,h.1.congr (fun _ => Classical.not_not.symm)⟩
  union h := ⟨Analytic.union (fun i => (h i).1),
    (Analytic.inter (fun i => (h i).2)).congr (fun _ => not_exists.symm)⟩

private theorem cylinder {coord : Seq × Seq → Nat}
    (cont : ∀ {f g x y}, Converges f x → Converges g y →
      Eventually (fun n => coord (f n,g n)=coord (x,y))) (j) :
    biAnalytic.measurable (fun z => coord z=j) := by
  constructor
  · apply Analytic.of_closed
    intro _ _ _ _ _ _ l r _ hit
    obtain ⟨_,h,k⟩ := (hit.and (cont l r)).some
    exact k.symm.trans h
  · apply Analytic.of_closed
    intro _ _ _ _ _ _ l r _ hit
    obtain ⟨_,h,k⟩ := (hit.and (cont l r)).some
    exact fun e => h (k.trans e)

theorem analytic_of_borel {p : Seq × Seq → Prop} (h : pairSpace.measurable p) : Analytic p :=
  (h biAnalytic (fun _ atom => by
    rcases atom with ⟨i,j,rfl⟩|⟨i,j,rfl⟩
    · exact cylinder (coord:=fun z => z.1 i) (fun l _ => l i) j
    · exact cylinder (coord:=fun z => z.2 i) (fun _ r => r i) j)).1

def Closed2 (F : Seq → Seq → Prop) := ∀ {f g x y}, Converges f x → Converges g y →
  Eventually (fun n => F (f n) (g n)) → F x y

/-- Flatten the two witnesses of an iterated projection into one Baire coordinate. -/
theorem closed_projection {p : Seq × Seq → Prop} (h : pairSpace.measurable p) :
    ∃ F, Closed2 F ∧ ∀ x, (∃ y,p (x,y)) ↔ ∃ w,F x w := by
  obtain ⟨A,cl,rep⟩ := analytic_of_borel h
  refine ⟨fun x w => A x (row w 0) (row w 1),fun l r => cl l (r.row 0) (r.row 1),fun x => ?_⟩
  constructor
  · rintro ⟨y,hit⟩
    obtain ⟨v,av⟩ := (rep _ _).mp hit
    refine ⟨pack (fun i => if i=0 then y else v),?_⟩
    simpa only [row_pack,ite_true,ite_false,Nat.one_ne_zero] using av
  · rintro ⟨w,aw⟩
    exact ⟨_,(rep _ _).mpr ⟨_,aw⟩⟩

end FaithfulBorel.BorelSeparation
end

/-! ## Source module BorelSeparation -/
section
/-! Lusin separation by simultaneous refinement of two inseparable projections. -/
namespace FaithfulBorel.BorelSeparation

private def Separable (A B : Seq → Seq → Prop) := ∃ s : Seq → Prop,
  sequenceSpace.measurable s ∧ (∀ x u,A x u → s x) ∧ (∀ x v,B x v → ¬s x)

private def narrow (A : Seq → Seq → Prop) (digit : Seq → Seq → Nat) (i : Nat) :=
  fun x y => A x y ∧ digit x y=i

/-- Nonseparability is inherited by some piece of a countable union on
either side. The separators combine by countable union or intersection. -/
private theorem choose_left {A B} (bad : ¬Separable A B) (digit : Seq → Seq → Nat) :
    ∃ i,¬Separable (narrow A digit i) B := by
  classical
  apply Classical.byContradiction
  intro no
  have all (i) : Separable (narrow A digit i) B := Classical.byContradiction (fun h => no ⟨i,h⟩)
  apply bad
  refine ⟨fun x => ∃ i,(all i).choose x,sequenceSpace.union (fun i => (all i).choose_spec.1),?_,?_⟩
  · intro x y a; exact ⟨_,(all (digit x y)).choose_spec.2.1 _ _ ⟨a,rfl⟩⟩
  · intro x y b; rintro ⟨i,h⟩; exact (all i).choose_spec.2.2 _ _ b h

private theorem choose_right {A B} (bad : ¬Separable A B) (digit : Seq → Seq → Nat) :
    ∃ i,¬Separable A (narrow B digit i) := by
  classical
  apply Classical.byContradiction
  intro no
  have all (i) : Separable A (narrow B digit i) := Classical.byContradiction (fun h => no ⟨i,h⟩)
  apply bad
  refine ⟨fun x => ∀ i,(all i).choose x,sequenceSpace.allNat (fun i => (all i).choose_spec.1),?_,?_⟩
  · intro x y a i; exact (all i).choose_spec.2.1 _ _ a
  · intro x y b hit; exact (all (digit x y)).choose_spec.2.2 _ _ ⟨b,rfl⟩ (hit _)

private structure Node where
  left : Seq → Seq → Prop
  right : Seq → Seq → Prop
  bad : ¬Separable left right

private structure Next (A : Node) (n : Nat) where
  node : Node
  x : Nat
  u : Nat
  v : Nat
  left : ∀ a b, node.left a b → A.left a b ∧ a n=x ∧ b n=u
  right : ∀ a b, node.right a b → A.right a b ∧ a n=x ∧ b n=v

private noncomputable def refineAt (A : Node) (n : Nat) : Next A n := by
  classical
  let d (x _ : Seq) := x n
  let e (_ u : Seq) := u n
  let h₁ := choose_left A.bad d
  let h₂ := choose_left h₁.choose_spec e
  let h₃ := choose_right h₂.choose_spec d
  let h₄ := choose_right h₃.choose_spec e
  let N : Node := ⟨_,_,h₄.choose_spec⟩
  have eq : h₁.choose=h₃.choose := by
    apply Classical.byContradiction; intro ne
    apply N.bad
    exact ⟨fun x => x n=h₁.choose,coordinate _ _,fun _ _ a => a.1.2,
      fun _ _ b h => ne (h.symm.trans b.1.2)⟩
  exact ⟨N,h₁.choose,h₂.choose,h₄.choose,fun _ _ a => ⟨a.1.1,a.1.2,a.2⟩,
    fun _ _ b => ⟨b.1.1,b.1.2.trans eq.symm,b.2⟩⟩

private def Sub (A B : Node) :=
  (∀ x u,A.left x u → B.left x u) ∧ (∀ x v,A.right x v → B.right x v)

private theorem Node.inhabited (A : Node) : (∃ z : Seq × Seq,A.left z.1 z.2) ∧ (∃ z : Seq × Seq,A.right z.1 z.2) :=
  ⟨Classical.byContradiction (fun no => A.bad ⟨fun _ => False,sequenceSpace.const False,
    fun x y a => no ⟨(x,y),a⟩,fun _ _ _ => id⟩),
   Classical.byContradiction (fun no => A.bad ⟨fun _ => True,sequenceSpace.all,
    fun _ _ _ => trivial,fun x y b _ => no ⟨(x,y),b⟩⟩)⟩

private theorem closed_separation {A B : Seq → Seq → Prop} (ca : Closed2 A) (cb : Closed2 B)
    (disjoint : ∀ x u v,A x u → B x v → False) : Separable A B := by
  classical
  apply Classical.byContradiction
  intro bad
  let s (n : Nat) : Node := Nat.rec ⟨A,B,bad⟩ (fun i p => (refineAt p i).node) n
  let step (n) := refineAt (s n) n
  have sub {i k} (h : i≤k) : Sub (s k) (s i) := by
    induction k with
    | zero => have eq : i=0 := by omega
              subst i; exact ⟨fun _ _ => id,fun _ _ => id⟩
    | succ k ih =>
      by_cases eq : i=k+1
      · subst i; exact ⟨fun _ _ => id,fun _ _ => id⟩
      · have prev := ih (by omega)
        exact ⟨fun x u a => prev.1 x u ((step k).left _ _ a).1,
          fun x v b => prev.2 x v ((step k).right _ _ b).1⟩
  let l (n) := (s n).inhabited.1.choose
  let r (n) := (s n).inhabited.2.choose
  have hl (n) : (s n).left (l n).1 (l n).2 := (s n).inhabited.1.choose_spec
  have hr (n) : (s n).right (r n).1 (r n).2 := (s n).inhabited.2.choose_spec
  have lc (i n) (h : i+1≤n) := ((step i).left _ _ ((sub h).1 _ _ (hl n))).2
  have rc (i n) (h : i+1≤n) := ((step i).right _ _ ((sub h).2 _ _ (hr n))).2
  let x := fun i => (step i).x
  let u := fun i => (step i).u
  let v := fun i => (step i).v
  have a : A x u := ca (f:=fun n => (l n).1) (g:=fun n => (l n).2)
    (fun i => ⟨i+1,fun n h => (lc i n h).1⟩) (fun i => ⟨i+1,fun n h => (lc i n h).2⟩)
    ⟨0,fun n h => (sub h).1 _ _ (hl n)⟩
  have b : B x v := cb (f:=fun n => (r n).1) (g:=fun n => (r n).2)
    (fun i => ⟨i+1,fun n h => (rc i n h).1⟩) (fun i => ⟨i+1,fun n h => (rc i n h).2⟩)
    ⟨0,fun n h => (sub h).2 _ _ (hr n)⟩
  exact disjoint x u v a b

/-- Lusin separation for disjoint projections of Borel subsets of Baire
space squared. No regularity assumption is made on the projections. -/
theorem separate (P Q : Seq × Seq → Prop) (p : pairSpace.measurable P) (q : pairSpace.measurable Q)
    (disjoint : ∀ x y z,P (x,y) → Q (x,z) → False) :
    ∃ s, sequenceSpace.measurable s ∧ (∀ x y,P (x,y) → s x) ∧ (∀ x z,Q (x,z) → ¬s x) := by
  obtain ⟨A,ca,ra⟩ := closed_projection p
  obtain ⟨B,cb,rb⟩ := closed_projection q
  have apart (x u v) (a : A x u) (b : B x v) : False := by
    obtain ⟨y,py⟩ := (ra x).mpr ⟨u,a⟩
    obtain ⟨z,qz⟩ := (rb x).mpr ⟨v,b⟩
    exact disjoint x y z py qz
  obtain ⟨s,hs,pos,neg⟩ := closed_separation ca cb apart
  exact ⟨s,hs,fun x y py => let h := (ra x).mp ⟨y,py⟩; pos x h.choose h.choose_spec,
    fun x z qz => let h := (rb x).mp ⟨z,qz⟩; neg x h.choose h.choose_spec⟩

end FaithfulBorel.BorelSeparation
end

/-! ## Source module NativeFinal -/
section
namespace FaithfulBorel

/-- The Borel projection separation input used in composing faithful reductions. -/
theorem projectionSeparation : ProjectionSeparation :=
  WitnessCoding.of_baire BorelSeparation.separate

/-- The graph reduction supplied by the one-point sum of rigid Boolean algebras. -/
theorem graphs_to_boolean_algebras :
    ∃ f, IsFaithfulReduction graphSpace baSpace GraphEq BAEq f := by
  obtain ⟨R⟩ := KetonenInterface.onStrict RigidKetonen.reductionInterface
  exact ⟨_,faithfulGraphReduction R⟩

/-- A single Borel graph-to-algebra map preserves and reflects isomorphism and
has Borel isomorphism saturation on every invariant Borel graph class. -/
theorem booleanAlgebras_faithfullyBorelComplete : BooleanAlgebraSubmission.Statement := by
  obtain ⟨f,h⟩ := graphs_to_boolean_algebras
  exact nativeChallenge_of_reduction h projectionSeparation

/-- The composition argument with its graph universality input made explicit. -/
theorem booleanAlgebras_complete_of_graphUniversality
    (graphs : FaithfullyBorelComplete graphSpace GraphEq) : FaithfullyBorelComplete baSpace BAEq :=
  booleanAlgebras_faithfullyBorelComplete_of_inputs RigidKetonen.reductionInterface graphs projectionSeparation

end FaithfulBorel

/-- The public challenge theorem, in the namespace of the comparison statement. -/
theorem BooleanAlgebraChallenge.booleanAlgebras_faithfullyBorelComplete :
    BooleanAlgebraSubmission.Statement := FaithfulBorel.booleanAlgebras_faithfullyBorelComplete
end

/-! ## Source module GraphUniversalCode -/
section
namespace FaithfulBorel.GraphUniversal

structure Bij (A B : Type) where
  toFun : A → B
  invFun : B → A
  left : ∀ a, invFun (toFun a)=a
  right : ∀ b, toFun (invFun b)=b

theorem Bij.inj {A B} (e : Bij A B) {a b} (eq : e.toFun a=e.toFun b) : a=b :=
  (e.left a).symm.trans ((congrArg e.invFun eq).trans (e.left b))

def Bij.symm {A B} (e : Bij A B) : Bij B A := ⟨e.invFun,e.toFun,e.right,e.left⟩
def Bij.comp {A B D} (e : Bij B D) (f : Bij A B) : Bij A D :=
  ⟨e.toFun ∘ f.toFun,f.invFun ∘ e.invFun,fun x => (congrArg f.invFun (e.left _)).trans (f.left x),
    fun x => (congrArg e.toFun (f.right _)).trans (e.right x)⟩

inductive Main (k : Nat → Nat)
  | base (n : Nat)
  | truth
  | tuple (s : Nat) (t : Fin (k s) → Nat)
  | port (s : Nat) (t : Fin (k s) → Nat) (i : Fin (k s))

def tag {k} : Main k → Nat
  | .base _ => 2
  | .truth => 3
  | .tuple s _ => 2*s+4
  | .port _ _ i => 2*i.val+5

theorem tag_two {k} (x : Main k) : 2 ≤ tag x := by cases x <;> simp [tag] <;> omega

inductive V (k : Nat → Nat)
  | main (x : Main k)
  | leaf (x : Main k) (i : Fin (tag x))

def link {k} (A : RelCode k) : Main k → Main k → Prop
  | .truth,.tuple s t => A s t
  | .tuple s t,.truth => A s t
  | .tuple s t,.port s' t' _ => Main.tuple s t = Main.tuple s' t'
  | .port s t _,.tuple s' t' => Main.tuple s' t' = Main.tuple s t
  | .base n,.port _ t i => n=t i
  | .port _ t i,.base n => n=t i
  | _,_ => False

def edge {k} (A : RelCode k) : V k → V k → Prop
  | .main x,.main y => link A x y
  | .main x,.leaf y _ => x=y
  | .leaf x _,.main y => y=x
  | .leaf ..,.leaf .. => False

theorem edge_symm {k} (A : RelCode k) (x y : V k) : edge A x y ↔ edge A y x := by
  cases x with
  | main x => cases y with
    | main y => cases x <;> cases y <;> exact Iff.rfl
    | leaf _ _ => rfl
  | leaf x i => cases y <;> exact Iff.rfl

theorem edge_irrefl {k} (A : RelCode k) (x : V k) : ¬ edge A x x := by
  cases x with
  | main x => cases x <;> exact id
  | leaf _ _ => exact id

private def pair (a b : Nat) := StrictPresentation.tupleCode (n:=2) (Fin.cases a (fun _ => b))
private theorem pair_inj {a b c d} (h : pair a b=pair c d) : a=c ∧ b=d :=
  ⟨congrFun (StrictPresentation.tupleCode_inj h) 0,congrFun (StrictPresentation.tupleCode_inj h) 1⟩

private def mainCode {k} : Main k → Nat
  | .base n => 4*n
  | .truth => 1
  | .tuple s t => 4 * pair s (StrictPresentation.tupleCode t) + 2
  | .port s t i => 4 * pair s (pair (StrictPresentation.tupleCode t) i.val) + 3

private theorem main_inj {k} {x y : Main k} (h : mainCode x=mainCode y) : x=y := by
  cases x <;> cases y <;> simp only [mainCode] at h <;> try omega <;> try rfl
  case truth.truth => rfl
  case base.base => congr 1; omega
  case tuple.tuple s t u v =>
    obtain ⟨rfl,eq⟩ := pair_inj (show pair s (StrictPresentation.tupleCode t)=pair u (StrictPresentation.tupleCode v) by omega)
    rw [StrictPresentation.tupleCode_inj eq]
  case port.port s t i u v j =>
    obtain ⟨rfl,eq⟩ := pair_inj (show pair s (pair (StrictPresentation.tupleCode t) i.val)=
      pair u (pair (StrictPresentation.tupleCode v) j.val) by omega)
    obtain ⟨e,d⟩ := pair_inj eq
    rw [StrictPresentation.tupleCode_inj e,Fin.ext d]

private def vcode {k} : V k → Nat
  | .main x => 2 * mainCode x
  | .leaf x i => 2 * pair (mainCode x) i.val + 1

private theorem v_inj {k} {x y : V k} (h : vcode x=vcode y) : x=y := by
  cases x <;> cases y <;> simp only [vcode] at h <;> try omega
  case main.main x y => exact congrArg _ (main_inj (by omega))
  case leaf.leaf x i y j =>
    obtain ⟨e,d⟩ := pair_inj (show pair (mainCode x) i.val=pair (mainCode y) j.val by omega)
    cases main_inj e
    rw [Fin.ext d]

private def used (k : Nat → Nat) (_ : Unit) (n : Nat) := ∃ x : V k, vcode x=n
private theorem unbounded (k : Nat → Nat) (_ : Unit) (m : Nat) : ∃ n ≥ m, used k () n :=
  ⟨8*m,by omega,V.main (.base m),by simp [vcode,mainCode]; omega⟩

/-- A fixed numbering of the vertices independent of all relation tables. -/
noncomputable def numbering (k : Nat → Nat) : Bij Nat (V k) := by
  let atN (n : Nat) : V k := (OnePoint.enum_mem (unbounded k) () n).choose
  have code (n) : vcode (atN n) = OnePoint.enum (used k) (unbounded k) () n :=
    (OnePoint.enum_mem (unbounded k) () n).choose_spec
  have onto (v : V k) : ∃ n, atN n = v := by
    obtain ⟨n,hn⟩ := OnePoint.enum_surjective (unbounded k) () _ ⟨v,rfl⟩
    exact ⟨n,v_inj ((code n).trans hn)⟩
  exact ⟨atN,fun v => (onto v).choose,fun n =>
    OnePoint.enum_injective (unbounded k) () ((code _).symm.trans ((congrArg vcode (onto _).choose_spec).trans (code n))),
    fun v => (onto v).choose_spec⟩

noncomputable def encode {k} (A : RelCode k) : Graph where
  adj i j := edge A ((numbering k).toFun i) ((numbering k).toFun j)
  symm := fun h => (edge_symm _ _ _).mp h
  loopless _ := edge_irrefl _ _

theorem encode_borel (k) : SigmaSpace.Map (relSpace k) graphSpace (@encode k) := by
  apply SigmaSpace.map_generated
  rintro _ ⟨i,j,rfl⟩
  change (relSpace k).measurable (fun A => edge A ((numbering k).toFun i) ((numbering k).toFun j))
  generalize (numbering k).toFun i=x
  generalize (numbering k).toFun j=y
  cases x with
  | leaf x i => cases y <;> exact (relSpace k).const _
  | main x => cases y with
    | leaf _ _ => exact (relSpace k).const _
    | main y => cases x <;> cases y <;> first | exact (relSpace k).const _ | exact SigmaSpace.ofAtom ⟨_,_,rfl⟩

end FaithfulBorel.GraphUniversal
end

/-! ## Source module GraphUniversalCounting -/
section
namespace FaithfulBorel.GraphUniversal

variable {X : Type} (S : SigmaSpace X)

theorem finExists {n} {P : X → Fin n → Prop} (hm : ∀ i, S.measurable (fun x => P x i)) :
    S.measurable (fun x => ∃ i, P x i) := by
  let q (j : Nat) := if h : j<n then fun x => P x ⟨j,h⟩ else fun _ => False
  have hq j : S.measurable (q j) := by by_cases h : j<n <;> simp [q,h,hm,S.const]
  apply S.congr (S.union hq)
  intro x
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : j<n
    · exact ⟨⟨j,h⟩,by simpa [q,h] using hj⟩
    · simp [q,h] at hj
  · rintro ⟨i,hi⟩; exact ⟨i.val,by simpa [q,i.isLt] using hi⟩

theorem finAll {n} {P : X → Fin n → Prop} (hm : ∀ i, S.measurable (fun x => P x i)) :
    S.measurable (fun x => ∀ i, P x i) := by
  classical
  apply S.congr (S.compl (finExists S (fun i => S.compl (hm i)))); simp

theorem tupleExists {n} {P : X → (Fin n → Nat) → Prop} (hm : ∀ t, S.measurable (fun x => P x t)) :
    S.measurable (fun x => ∃ t, P x t) := by
  classical
  let read (z : Nat) : Fin n → Nat := if h : ∃ t : Fin n → Nat, StrictPresentation.tupleCode t=z
    then h.choose else fun _ => 0
  have hread (t : Fin n → Nat) : read (StrictPresentation.tupleCode t)=t := by
    have e : ∃ v : Fin n → Nat, StrictPresentation.tupleCode v=StrictPresentation.tupleCode t := ⟨t,rfl⟩
    simp only [read,dite_eq_left e]
    exact StrictPresentation.tupleCode_inj e.choose_spec
  apply S.congr (S.union (fun z => hm (read z)))
  exact fun x => ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨t,h⟩ => ⟨_,hread t ▸ h⟩⟩

def Lists (P : Nat → Prop) (n : Nat) := ∃ v : Fin n → Nat,
  (∀ i j, v i=v j → i=j) ∧ ∀ a, P a ↔ ∃ i, v i=a

theorem lists_borel {P : X → Nat → Prop} (hm : ∀ z, S.measurable (fun x => P x z)) (n : Nat) :
    S.measurable (fun x => Lists (P x) n) :=
  tupleExists S (fun f => S.inter (S.const (∀ i j, f i=f j → i=j))
    (S.allNat (fun z => S.iffSet (hm z) (S.const (∃ i, f i=z)))))

theorem lists_transfer {P Q : Nat → Prop} (e : Bij Nat Nat) (h : ∀ x, P x ↔ Q (e.toFun x)) {n}
    (v : Lists P n) : Lists Q n := by
  obtain ⟨v,iv,s⟩ := v
  refine ⟨e.toFun ∘ v,fun i j eq => iv i j (e.inj eq),fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨i,hi⟩ := (s _).mp ((h _).mpr ((e.right y).symm ▸ hy))
    exact ⟨i,(congrArg e.toFun hi).trans (e.right y)⟩
  · rintro ⟨i,rfl⟩; exact (h _).mp ((s _).mpr ⟨i,rfl⟩)

private theorem image_bound {n} (f : Fin n → Nat) (inj : ∀ i j, f i=f j → i=j)
    (xs : List Nat) (inside : ∀ i, f i ∈ xs) : n ≤ xs.length := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    have ht : ∀ i : Fin n, f i.succ ∈ xs.erase (f 0) := by
      intro i
      apply (List.mem_erase_of_ne (show f i.succ ≠ f 0 from fun h =>
        Fin.succ_ne_zero i (inj _ _ h))).mpr (inside _)
    have h := ih (fun i => f i.succ) (fun i j e => Fin.succ_inj.mp (inj _ _ e)) _ ht
    have hz := List.length_erase_of_mem (inside 0)
    have pos : 0 < xs.length := List.length_pos_of_mem (inside 0)
    omega

theorem inj_fin_le {n m} (f : Fin n → Fin m) (inj : ∀ i j, f i=f j → i=j) : n≤m := by
  have h := image_bound (fun i => (f i).val) (fun i j e => inj i j (Fin.ext e)) (List.range m)
    (fun i => List.mem_range.mpr (f i).isLt)
  simpa using h

theorem lists_unique {P : Nat → Prop} {n m} (p : Lists P n) (q : Lists P m) : n=m := by
  have le {a b} (p : Lists P a) (q : Lists P b) : a≤b := by
    obtain ⟨f,fi,fr⟩ := p
    obtain ⟨g,_,gr⟩ := q
    have im (i : Fin a) := (gr (f i)).mp ((fr _).mpr ⟨i,rfl⟩)
    exact inj_fin_le (fun i => (im i).choose) (fun i j e =>
      fi i j ((im i).choose_spec.symm.trans ((congrArg g e).trans (im j).choose_spec)))
  exact Nat.le_antisymm (le p q) (le q p)

end FaithfulBorel.GraphUniversal
end

/-! ## Source module GraphUniversalRead -/
section
namespace FaithfulBorel.GraphUniversal

variable {k : Nat → Nat}

/-- An arbitrary relabeling of a graph produced by the code. -/
structure Copy (A : RelCode k) (G : Graph) extends Bij (V k) Nat where
  adj : ∀ x y, edge A x y ↔ G.adj (toFun x) (toFun y)

noncomputable def idCopy (A : RelCode k) : Copy A (encode A) where
  toBij := (numbering k).symm
  adj x y := by change edge A x y ↔ edge A ((numbering k).toFun ((numbering k).invFun x)) ((numbering k).toFun ((numbering k).invFun y)); rw [(numbering k).right,(numbering k).right]

noncomputable def copyOfIso {A : RelCode k} {G : Graph} (e : GraphIso (encode A) G) : Copy A G where
  toBij := (⟨e.toFun,e.invFun,e.left_inv,e.right_inv⟩ : Bij Nat Nat).comp (idCopy A).toBij
  adj x y := ((idCopy A).adj x y).trans (e.map_adj _ _)

noncomputable def Copy.toIso {A : RelCode k} {G} (c : Copy A G) : GraphIso (encode A) G where
  toFun n := c.toFun ((numbering k).toFun n)
  invFun n := (numbering k).invFun (c.invFun n)
  left_inv n := (congrArg (numbering k).invFun (c.left _)).trans ((numbering k).left n)
  right_inv n := (congrArg c.toFun ((numbering k).right _)).trans (c.right n)
  map_adj _ _ := c.adj _ _

def Leaf (G : Graph) (x : Nat) := ∃ y, G.adj x y ∧ ∀ z, G.adj x z → z=y

def Tagged (G : Graph) (n x : Nat) := 2≤n ∧ Lists (fun z => G.adj x z ∧ Leaf G z) n

theorem leaf_borel x : graphSpace.measurable (fun G => Leaf G x) :=
  graphSpace.union (fun y => graphSpace.inter (measurable_edge x y)
    (graphSpace.allNat (fun z => graphSpace.imp (measurable_edge x z) (graphSpace.const (z=y)))))

theorem tagged_borel n x : graphSpace.measurable (fun G => Tagged G n x) :=
  graphSpace.inter (graphSpace.const _) (lists_borel graphSpace
    (fun z => graphSpace.inter (measurable_edge x z) (leaf_borel z)) n)

namespace Copy
variable {A : RelCode k} {G : Graph} (c : Copy A G)

theorem leaf (m : Main k) (i : Fin (tag m)) : Leaf G (c.toFun (.leaf m i)) := by
  refine ⟨c.toFun (.main m),(c.adj _ _).mp rfl,?_⟩
  intro z h
  obtain ⟨v,rfl⟩ : ∃ v, c.toFun v=z := ⟨c.invFun z,c.right z⟩
  have e := (c.adj _ _).mpr h
  cases v with
  | main x => exact congrArg (fun w => c.toFun (.main w)) e
  | leaf _ _ => exact False.elim e

theorem main_not_leaf (m : Main k) : ¬ Leaf G (c.toFun (.main m)) := by
  let j : Fin (tag m) := ⟨0,Nat.lt_of_lt_of_le (by decide : 0<2) (tag_two m)⟩
  let i : Fin (tag m) := ⟨1,tag_two m⟩
  intro ⟨_,_,uniq⟩
  have e := c.inj ((uniq _ ((c.adj (.main m) (.leaf m j)).mp rfl)).trans
    (uniq _ ((c.adj (.main m) (.leaf m i)).mp rfl)).symm)
  have eq : j=i := eq_of_heq (V.leaf.inj e).2
  exact Nat.zero_ne_one (congrArg Fin.val eq)

theorem leaf_neighbours (m : Main k) (z : Nat) :
    G.adj (c.toFun (.main m)) z ∧ Leaf G z ↔ ∃ i, c.toFun (.leaf m i)=z := by
  constructor
  · rintro ⟨adj,hl⟩
    obtain ⟨v,rfl⟩ : ∃ v, c.toFun v=z := ⟨c.invFun z,c.right z⟩
    have e := (c.adj _ _).mpr adj
    cases v with
    | main x => exact False.elim (c.main_not_leaf x hl)
    | leaf y i => change m=y at e; subst y; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩; exact ⟨(c.adj _ _).mp rfl,c.leaf m i⟩

theorem tagged_main (m : Main k) (n : Nat) : Tagged G n (c.toFun (.main m)) ↔ n=tag m := by
  have l : Lists (fun z => G.adj (c.toFun (.main m)) z ∧ Leaf G z) (tag m) :=
    ⟨fun j => c.toFun (.leaf m j),fun i j eq => by have e := c.inj eq; cases e; rfl,c.leaf_neighbours m⟩
  exact ⟨fun h => lists_unique h.2 l,fun e => e ▸ ⟨tag_two m,l⟩⟩

theorem untagged_leaf (m : Main k) (i : Fin (tag m)) (n : Nat) :
    ¬ Tagged G n (c.toFun (.leaf m i)) := by
  rintro ⟨two,f,_,hf⟩
  let j : Fin n := ⟨0,by omega⟩
  have h := (hf (f j)).mpr ⟨j,rfl⟩
  obtain ⟨_,_,uniq⟩ := c.leaf m i
  have eq := (uniq _ h.1).trans (uniq _ ((c.adj (.leaf m i) (.main m)).mp rfl)).symm
  exact c.main_not_leaf m (eq ▸ h.2)

theorem inspect {n x} (h : Tagged G n x) : ∃ m, n=tag m ∧ c.toFun (.main m)=x := by
  obtain ⟨v,rfl⟩ : ∃ v, c.toFun v=x := ⟨c.invFun x,c.right x⟩
  cases v with
  | main m => exact ⟨m,(c.tagged_main _ _).mp h,rfl⟩
  | leaf m i => exact False.elim (c.untagged_leaf m i n h)

theorem base_iff (x : Nat) : Tagged G 2 x ↔ ∃ n, c.toFun (.main (.base n))=x := by
  constructor
  · intro h
    obtain ⟨m,t,rfl⟩ := c.inspect h
    cases m <;> simp [tag] at t <;> try omega
    exact ⟨_,rfl⟩
  · rintro ⟨n,rfl⟩; exact (c.tagged_main _ _).mpr rfl

theorem truth_iff (x : Nat) : Tagged G 3 x ↔ c.toFun (.main .truth)=x := by
  constructor
  · intro h
    obtain ⟨m,t,rfl⟩ := c.inspect h
    cases m <;> simp [tag] at t <;> try omega
  · rintro rfl; exact (c.tagged_main _ _).mpr rfl

theorem tuple_iff (s x : Nat) :
    Tagged G (2*s+4) x ↔ ∃ t : Fin (k s) → Nat, c.toFun (.main (.tuple s t))=x := by
  constructor
  · intro h
    obtain ⟨m,t,rfl⟩ := c.inspect h
    cases m with
    | tuple u t' => have same : s=u := by simp [tag] at t; omega
                    subst u; exact ⟨_,rfl⟩
    | base _ | truth | port _ _ _ => simp [tag] at t <;> omega
  · rintro ⟨t,rfl⟩; exact (c.tagged_main _ _).mpr rfl

theorem port_iff (j x : Nat) :
    Tagged G (2*j+5) x ↔ ∃ s, ∃ t : Fin (k s) → Nat, ∃ i : Fin (k s), i.val=j ∧ c.toFun (.main (.port s t i))=x := by
  constructor
  · intro h
    obtain ⟨m,t,rfl⟩ := c.inspect h
    cases m with
    | port s v i => exact ⟨s,v,i,by simp [tag] at t; omega,rfl⟩
    | base _ | truth | tuple _ _ => simp [tag] at t <;> omega
  · rintro ⟨s,v,i,rfl,rfl⟩; exact (c.tagged_main _ _).mpr rfl

end Copy

end FaithfulBorel.GraphUniversal
end

/-! ## Source module GraphUniversalRename -/
section
namespace FaithfulBorel.GraphUniversal
variable {k : Nat → Nat}

def rename (f : Nat → Nat) : Main k → Main k
  | .base n => .base (f n)
  | .truth => .truth
  | .tuple s t => .tuple s (f ∘ t)
  | .port s t i => .port s (f ∘ t) i

theorem rename_tag (f : Nat → Nat) (m : Main k) : tag (rename f m)=tag m := by cases m <;> rfl
private theorem undo {f g : Nat → Nat} (h : ∀ x, g (f x)=x) (m : Main k) : rename g (rename f m)=m := by
  have eq {n} (t : Fin n → Nat) : g ∘ f ∘ t=t := funext (fun i => h (t i))
  cases m <;> simp [rename,eq,h]

def renameBij (e : Bij Nat Nat) : Bij (Main k) (Main k) :=
  ⟨rename e.toFun,rename e.invFun,undo e.left,undo e.right⟩

def renameV (f : Nat → Nat) : V k → V k
  | .main m => .main (rename f m)
  | .leaf m i => .leaf (rename f m) (Fin.cast (rename_tag f m).symm i)

private theorem undoV {f g : Nat → Nat} (h : ∀ x,g (f x)=x) (m : V k) : renameV g (renameV f m)=m := by
  cases m with
  | main m => exact congrArg V.main (undo h m)
  | leaf m i =>
    change V.leaf (rename g (rename f m)) _ = V.leaf m i
    have same (n : Main k) (hn : n=m) (j : Fin (tag n)) (hj : j.val=i.val) : V.leaf n j=V.leaf m i := by
      subst n; rw [Fin.ext hj]
    exact same _ (undo h m) _ rfl

theorem link_rename {A B : RelCode k} (e : Bij Nat Nat) (rel : ∀ s t, A s t ↔ B s (e.toFun ∘ t))
    (m n : Main k) : link A m n ↔ link B (rename e.toFun m) (rename e.toFun n) := by
  have tuples {s u} {t : Fin (k s) → Nat} {v : Fin (k u) → Nat} :
      Main.tuple s t = Main.tuple u v ↔ Main.tuple s (e.toFun ∘ t) = Main.tuple u (e.toFun ∘ v) :=
    ⟨congrArg (rename e.toFun),(renameBij e).inj (a := Main.tuple s t) (b := Main.tuple u v)⟩
  have eq (x y) : x=y ↔ e.toFun x=e.toFun y := ⟨congrArg _,e.inj⟩
  cases m <;> cases n <;> first | exact Iff.rfl | exact tuples | exact rel _ _ | exact eq _ _

theorem copyRename {A B : RelCode k} {G} (c : Copy B G) (e : Bij Nat Nat)
    (rel : ∀ s t, A s t ↔ B s (e.toFun ∘ t)) : Nonempty (Copy A G) := by
  let v : Bij (V k) (V k) := ⟨renameV e.toFun,renameV e.invFun,undoV e.left,undoV e.right⟩
  refine ⟨⟨c.toBij.comp v,fun x y => ?_⟩⟩
  apply Iff.trans _ (c.adj (v.toFun x) (v.toFun y))
  cases x with
  | leaf x i =>
    cases y with
    | leaf _ _ => rfl
    | main y => exact ⟨congrArg (rename e.toFun),(renameBij e).inj⟩
  | main x =>
    cases y with
    | leaf y i => exact ⟨congrArg (rename e.toFun),(renameBij e).inj⟩
    | main y => exact link_rename e rel _ _

theorem iso_forward {A B : RelCode k} (h : RelIso A B) : GraphEq (encode A) (encode B) := by
  obtain ⟨f,g,hf,hg,rel⟩ := h
  obtain ⟨c⟩ := copyRename (idCopy B) ⟨f,g,hf,hg⟩ rel
  exact ⟨c.toIso⟩

end FaithfulBorel.GraphUniversal
end

/-! ## Source module GraphUniversalNames -/
section
namespace FaithfulBorel.GraphUniversal
variable {k : Nat → Nat}

def InfiniteBase (G : Graph) := ∀ n, ∃ m ≥ n, Tagged G 2 m
def baseSet (G : Graph) (m : Nat) := InfiniteBase G → Tagged G 2 m

theorem baseSet_borel (m : Nat) : graphSpace.measurable (fun G => baseSet G m) :=
  graphSpace.imp (graphSpace.allNat (fun n => graphSpace.union (fun j =>
    graphSpace.inter (graphSpace.const (j≥n)) (tagged_borel 2 j)))) (tagged_borel 2 m)

private theorem unboundedBaseSet (G : Graph) (n : Nat) : ∃ m ≥ n, baseSet G m := by
  classical
  by_cases h : InfiniteBase G
  · obtain ⟨m,hn,hm⟩ := h n
    exact ⟨m,hn,fun _ => hm⟩
  · exact ⟨n,Nat.le_refl n,fun h' => False.elim (h h')⟩

noncomputable def name := OnePoint.enum baseSet unboundedBaseSet
theorem name_borel n m : graphSpace.measurable (fun G => name G n=m) :=
  OnePoint.enum_measurable graphSpace baseSet_borel unboundedBaseSet n m

namespace Copy
variable {A : RelCode k} {G : Graph} (c : Copy A G)

include c in
theorem infiniteBase : InfiniteBase G := by
  intro n
  apply Classical.byContradiction; intro no
  let f (i : Nat) := c.toFun (.main (.base i))
  have bound (i : Nat) : f i<n := by
    apply Nat.lt_of_not_ge
    exact fun ge => no ⟨_,ge,(c.base_iff _).mpr ⟨i,rfl⟩⟩
  let g (x : Fin (n+1)) : Fin n := ⟨f x, bound x⟩
  have le := inj_fin_le g (fun i j eq => by
    have e : V.main (Main.base i.val : Main k)=V.main (.base j.val) := c.inj (congrArg Fin.val eq)
    exact Fin.ext (Main.base.inj (V.main.inj e)))
  omega

private theorem named (n : Nat) : ∃ m, c.toFun (.main (.base m))=name G n :=
  (c.base_iff _).mp (OnePoint.enum_mem unboundedBaseSet G n c.infiniteBase)

/-- Re-enumerating the definable domain supplies a permutation of the
    original structure, even when the whole coded graph is relabeled. -/
noncomputable def perm : Bij Nat Nat := by
  let f (n : Nat) := (c.named n).choose
  have eq (n) : c.toFun (.main (.base (f n)))=name G n := (c.named n).choose_spec
  have inj {i j} (h : f i=f j) : i=j := OnePoint.enum_injective unboundedBaseSet G
    ((eq i).symm.trans ((congrArg (fun v => c.toFun (.main (.base v))) h).trans (eq j)))
  have surj (m : Nat) : ∃ n, f n=m := by
    obtain ⟨n,hn⟩ := OnePoint.enum_surjective unboundedBaseSet G (c.toFun (.main (.base m)))
      (fun _ => (c.base_iff _).mpr ⟨m,rfl⟩)
    exact ⟨n,Main.base.inj (V.main.inj (c.inj ((eq n).trans hn)))⟩
  exact ⟨f,fun i => (surj i).choose,fun i => inj (surj (f i)).choose_spec,fun i => (surj i).choose_spec⟩

theorem perm_spec (n : Nat) : c.toFun (.main (.base (c.perm.toFun n)))=name G n := (c.named n).choose_spec

end Copy

def TupleAt (G : Graph) (s : Nat) (v : Fin (k s) → Nat) (x : Nat) : Prop :=
  Tagged G (2*s+4) x ∧ ∀ i, ∃ z, Tagged G (2*i.val+5) z ∧ G.adj x z ∧ G.adj z (name G (v i))

def Address (G : Graph) : Main k → Nat → Prop
  | .base n,x => name G n=x
  | .truth,x => Tagged G 3 x
  | .tuple s v,x => TupleAt G s v x
  | .port s v i,x => Tagged G (2*i.val+5) x ∧ ∃ y, TupleAt G s v y ∧ G.adj y x

def decode (k : Nat → Nat) (G : Graph) : RelCode k := fun s v =>
  ∃ x, ∃ y, Tagged G 3 x ∧ TupleAt G s v y ∧ G.adj x y

theorem tuple_borel (s v x) : graphSpace.measurable (fun G => @TupleAt k G s v x) := by
  apply graphSpace.inter (tagged_borel _ _)
  apply finAll
  intro i
  apply graphSpace.union
  intro z
  apply graphSpace.inter (tagged_borel _ _) (graphSpace.inter (measurable_edge _ _) ?_)
  apply graphSpace.congr (graphSpace.union (fun j => graphSpace.inter (name_borel (v i) j) (measurable_edge z j)))
  exact fun G => ⟨fun ⟨_, e,h⟩ => e.symm ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem addr_borel (m : Main k) (x) : graphSpace.measurable (fun G => Address G m x) := by
  cases m with
  | base n => exact name_borel _ _
  | truth => exact tagged_borel _ _
  | tuple s v => exact tuple_borel _ _ _
  | port s v i => exact graphSpace.inter (tagged_borel _ _) (graphSpace.union (fun y =>
    graphSpace.inter (tuple_borel _ _ _) (measurable_edge _ _)))

theorem decode_borel (k) : SigmaSpace.Map graphSpace (relSpace k) (decode k) := by
  apply SigmaSpace.map_generated
  rintro _ ⟨s,t,rfl⟩
  exact graphSpace.union (fun x => graphSpace.union (fun y => graphSpace.inter (tagged_borel _ _)
    (graphSpace.inter (tuple_borel s t y) (measurable_edge x y))))

namespace Copy
variable {A : RelCode k} {G : Graph} (c : Copy A G)

theorem tuple_spec (s v x) :
    TupleAt G s v x ↔ c.toFun (.main (.tuple s (c.perm.toFun ∘ v)))=x := by
  constructor
  · rintro ⟨h,coords⟩
    obtain ⟨t,rfl⟩ := (c.tuple_iff s _).mp h
    have eq (i) : t i=c.perm.toFun (v i) := by
      obtain ⟨z,tagged,inc,member⟩ := coords i
      obtain ⟨u,q,j,ej,rfl⟩ := (c.port_iff _ _).mp tagged
      have e : Main.tuple s t=Main.tuple u q := (c.adj _ _).mpr inc
      cases e
      have ji : j=i := Fin.ext ej
      subst j
      rw [←c.perm_spec] at member
      exact ((c.adj _ _).mpr member).symm
    rw [show t=c.perm.toFun ∘ v from funext eq]
  · rintro rfl
    refine ⟨(c.tuple_iff _ _).mpr ⟨_,rfl⟩,fun i => ⟨c.toFun (.main (.port s (c.perm.toFun ∘ v) i)),?_,?_,?_⟩⟩
    · exact (c.port_iff _ _).mpr ⟨_,_,i,rfl,rfl⟩
    · exact (c.adj _ _).mp rfl
    · rw [←c.perm_spec]; exact (c.adj _ _).mp rfl

theorem addr_spec (m : Main k) (x : Nat) :
    Address G m x ↔ c.toFun (.main (rename c.perm.toFun m))=x := by
  cases m with
  | base n => exact ((c.perm_spec n) ▸ Iff.rfl)
  | truth => exact c.truth_iff _
  | tuple s v => exact c.tuple_spec _ _ _
  | port s v i =>
    constructor
    · rintro ⟨ht,y,tu,adj⟩
      obtain ⟨u,t,j,ej,rfl⟩ := (c.port_iff _ _).mp ht
      obtain rfl := (c.tuple_spec _ _ _).mp tu
      have e : Main.tuple s (c.perm.toFun ∘ v) = Main.tuple u t := (c.adj _ _).mpr adj
      cases e
      obtain rfl := Fin.ext ej
      rfl
    · rintro rfl
      exact ⟨(c.port_iff _ _).mpr ⟨_,_,i,rfl,rfl⟩,_,(c.tuple_spec _ _ _).mpr rfl,(c.adj _ _).mp rfl⟩

theorem decode_spec (s v) : decode k G s v ↔ A s (c.perm.toFun ∘ v) := by
  constructor
  · rintro ⟨x,y,tr,tu,adj⟩
    obtain rfl := (c.truth_iff _).mp tr
    obtain rfl := (c.tuple_spec _ _ _).mp tu
    exact (c.adj _ _).mpr adj
  · intro h
    exact ⟨_,_,(c.truth_iff _).mpr rfl,(c.tuple_spec _ _ _).mpr rfl,(c.adj _ _).mp h⟩

include c in
theorem decoded_iso : RelIso (decode k G) A :=
  ⟨_,_,c.perm.left,c.perm.right,c.decode_spec⟩

end Copy
end FaithfulBorel.GraphUniversal
end

/-! ## Source module GraphUniversalRange -/
section
namespace FaithfulBorel.GraphUniversal

/-- A graph has one addressed root for each name, the prescribed adjacency
between these roots, and the prescribed finite number of leaves at each
root. Every vertex outside the roots must be one of these leaves. -/
structure Frame (k : Nat → Nat) (G : Graph) : Prop where
  total : ∀ m : Main k, ∃ x, Address G m x
  unique : ∀ (m : Main k) x y, Address G m x → Address G m y → x=y
  injective : ∀ (m n : Main k) x, Address G m x → Address G n x → m=n
  marked : ∀ (m : Main k) x, Address G m x → ¬Leaf G x ∧ Tagged G (tag m) x
  links : ∀ (m n : Main k) x y, Address G m x → Address G n y → (link (decode k G) m n ↔ G.adj x y)
  cover : ∀ x, (¬∃ m : Main k, Address G m x) →
    Leaf G x ∧ ∃ (m : Main k) (y : Nat), Address G m y ∧ G.adj y x

private noncomputable def names (k : Nat → Nat) (n : Nat) : Main k :=
  match (numbering k).toFun n with
  | .main m => m
  | .leaf m _ => m

private theorem names_onto {k} (m : Main k) : ∃ i,names k i=m := by
  refine ⟨(numbering k).invFun (.main m),?_⟩
  simp only [names,(numbering k).right]

private theorem all_names {k} {p : Main k → Graph → Prop} (h : ∀ m,graphSpace.measurable (p m)) :
    graphSpace.measurable (fun G => ∀ m,p m G) := by
  apply graphSpace.congr (graphSpace.allNat (fun i => h (names k i)))
  exact fun G => ⟨fun all m => let e := names_onto m; e.choose_spec ▸ all e.choose,
    fun all i => all (names k i)⟩

private theorem exists_name {k} {p : Main k → Graph → Prop} (h : ∀ m,graphSpace.measurable (p m)) :
    graphSpace.measurable (fun G => ∃ m,p m G) := by
  apply graphSpace.congr (graphSpace.union (fun i => h (names k i)))
  exact fun _ => ⟨fun ⟨i,hi⟩ => ⟨names k i,hi⟩,fun ⟨m,hm⟩ =>
    let e := names_onto m; ⟨e.choose,e.choose_spec.symm ▸ hm⟩⟩

private theorem link_borel (k) (m n : Main k) :
    graphSpace.measurable (fun G => link (decode k G) m n) := by
  cases m <;> cases n <;> first | exact graphSpace.const _ | exact decode_borel k _ (SigmaSpace.ofAtom ⟨_,_,rfl⟩)

/-- Recognition uses only countable quantification over labels and
coordinates of the relation table decoded from the given graph. -/
theorem frame_borel (k : Nat → Nat) : graphSpace.measurable (Frame k) := by
  have total := all_names (k:=k) (fun m => graphSpace.union (fun x => addr_borel m x))
  have uniq := all_names (k:=k) (fun m => graphSpace.allNat (fun x => graphSpace.allNat (fun y =>
    graphSpace.imp (addr_borel m x) (graphSpace.imp (addr_borel m y) (graphSpace.const (x=y))))))
  have inj := all_names (k:=k) (fun m => all_names (k:=k) (fun n => graphSpace.allNat (fun x =>
    graphSpace.imp (addr_borel m x) (graphSpace.imp (addr_borel n x) (graphSpace.const (m=n))))))
  have marked := all_names (k:=k) (fun m => graphSpace.allNat (fun x => graphSpace.imp (addr_borel m x)
    (graphSpace.inter (graphSpace.compl (leaf_borel x)) (tagged_borel (tag m) x))))
  have links := all_names (k:=k) (fun m => all_names (k:=k) (fun n => graphSpace.allNat (fun x =>
    graphSpace.allNat (fun y => graphSpace.imp (addr_borel m x) (graphSpace.imp (addr_borel n y)
      (graphSpace.iffSet (link_borel k m n) (measurable_edge x y)))))))
  have cover := graphSpace.allNat (fun x => graphSpace.imp
    (graphSpace.compl (exists_name (k:=k) (fun m => addr_borel m x)))
    (graphSpace.inter (leaf_borel x) (exists_name (k:=k) (fun m =>
      graphSpace.union (fun y => graphSpace.inter (addr_borel m y) (measurable_edge y x))))))
  apply graphSpace.congr (graphSpace.inter total (graphSpace.inter uniq (graphSpace.inter inj
    (graphSpace.inter marked (graphSpace.inter links cover)))))
  exact fun _ => ⟨fun ⟨t,u,i,m,e,c⟩ => ⟨t,u,i,m,e,c⟩,fun c => ⟨c.total,c.unique,c.injective,c.marked,c.links,c.cover⟩⟩

theorem frame_of_copy {k} {A : RelCode k} {G : Graph} (c : Copy A G) : Frame k G := by
  let e : Bij (Main k) (Main k) := renameBij c.perm
  have root (m : Main k) : Address G (e.invFun m) (c.toFun (.main m)) :=
    (c.addr_spec _ _).mpr (congrArg (fun n => c.toFun (.main n)) (e.right m))
  refine ⟨fun m => ⟨_,(c.addr_spec m _).mpr rfl⟩,?_,?_,?_,?_,?_⟩
  · intro m x y ax ay
    exact ((c.addr_spec _ _).mp ax).symm.trans ((c.addr_spec _ _).mp ay)
  · intro m n x ax bx
    exact e.inj (V.main.inj (c.inj (((c.addr_spec _ _).mp ax).trans ((c.addr_spec _ _).mp bx).symm)))
  · intro m x ax
    obtain rfl := (c.addr_spec _ _).mp ax
    exact ⟨c.main_not_leaf _, (c.tagged_main _ _).mpr (rename_tag c.perm.toFun m).symm⟩
  · intro m n x y ax by'
    obtain rfl := (c.addr_spec _ _).mp ax
    obtain rfl := (c.addr_spec _ _).mp by'
    exact (link_rename c.perm c.decode_spec m n).trans (c.adj (.main _) (.main _))
  · intro x nonroot
    obtain ⟨v,rfl⟩ : ∃ v,c.toFun v=x := ⟨c.invFun x,c.right x⟩
    cases v with
    | main m => exact (nonroot ⟨_,root m⟩).elim
    | leaf m i => exact ⟨c.leaf m i,_,_,root m,(c.adj _ _).mp rfl⟩

end FaithfulBorel.GraphUniversal
end

/-! ## Source module GraphUniversalGlue -/
section
namespace FaithfulBorel.GraphUniversal
variable {k : Nat → Nat} {A : RelCode k} {G : Graph}

/-- Complete an identification of the main vertices by independently
    matching their finite sets of pendant leaves. No measurable choices
    are needed for the isomorphism witness. -/
theorem glueCopy (root : Main k → Nat) (inj : ∀ m n, root m=root n → m=n)
    (marked : ∀ m, ¬ Leaf G (root m) ∧ Tagged G (tag m) (root m))
    (links : ∀ m n, link A m n ↔ G.adj (root m) (root n))
    (cover : ∀ x, (¬∃ m, root m=x) → Leaf G x ∧ ∃ m, G.adj (root m) x) : Nonempty (Copy A G) := by
  classical
  let leaf (m : Main k) := (marked m).2.2.choose
  have one (m : Main k) : ∀ i j, leaf m i=leaf m j → i=j := (marked m).2.2.choose_spec.1
  have fiber (m : Main k) (x : Nat) : G.adj (root m) x ∧ Leaf G x ↔ ∃ i, leaf m i=x :=
    (marked m).2.2.choose_spec.2 x
  have adjacent (m : Main k) (i) : G.adj (root m) (leaf m i) := ((fiber _ _).mpr ⟨i,rfl⟩).1
  have pendant (m : Main k) (i) : Leaf G (leaf m i) := ((fiber _ _).mpr ⟨i,rfl⟩).2
  have only (m : Main k) (i x) (hx : G.adj (leaf m i) x) : x=root m := by
    obtain ⟨_,_,uniq⟩ := pendant m i
    exact (uniq _ hx).trans (uniq _ (G.symm (adjacent m i))).symm
  let key : V k → Nat
    | .main m => root m
    | .leaf m i => leaf m i
  have ki (v w : V k) (eq : key v=key w) : v=w := by
    cases v with
    | main m =>
      cases w with
      | main n => exact congrArg V.main (inj _ _ eq)
      | leaf n i => change root m=leaf n i at eq; exact False.elim ((marked m).1 (eq.symm ▸ pendant n i))
    | leaf m i =>
      cases w with
      | main n => change leaf m i=root n at eq; exact False.elim ((marked n).1 (eq ▸ pendant m i))
      | leaf n j =>
        change leaf m i=leaf n j at eq
        have e : root n=root m := only _ i _ (eq.symm ▸ G.symm (adjacent n j))
        cases inj n m e
        exact congrArg _ (one _ _ _ eq)
  have surj (x) : ∃ v, key v=x := by
    by_cases yes : ∃ m, root m=x
    · obtain ⟨m,h⟩ := yes; exact ⟨.main m,h⟩
    · obtain ⟨hx,m,hm⟩ := cover x yes
      obtain ⟨i,hi⟩ := (fiber m x).mp ⟨hm,hx⟩
      exact ⟨.leaf m i,hi⟩
  refine ⟨⟨⟨key,fun x => (surj x).choose,fun x => ki _ _ (surj _).choose_spec,fun x => (surj x).choose_spec⟩,?_⟩⟩
  intro v w
  cases v with
  | main m =>
    cases w with
    | main n => exact links m n
    | leaf n i =>
      change m=n ↔ G.adj (root m) (leaf n i)
      exact ⟨fun h => h.symm ▸ adjacent n i, fun h => inj _ _ (only n i _ (G.symm h))⟩
  | leaf m i =>
    cases w with
    | main n =>
      change n=m ↔ G.adj (leaf m i) (root n)
      exact ⟨fun h => h.symm ▸ G.symm (adjacent m i), fun h => inj _ _ (only m i _ h)⟩
    | leaf n j =>
      change False ↔ G.adj (leaf m i) (leaf n j)
      exact ⟨False.elim,fun h => (marked m).1 ((only _ _ _ h) ▸ pendant n j)⟩

end FaithfulBorel.GraphUniversal
end

/-! ## Source module GraphUniversal -/
section
namespace FaithfulBorel.GraphUniversal
variable {k : Nat → Nat}

theorem copy_of_frame {G : Graph} (F : Frame k G) : Nonempty (Copy (decode k G) G) := by
  let root (m : Main k) := (F.total m).choose
  have addr (m : Main k) : Address G m (root m) := (F.total m).choose_spec
  apply glueCopy root
  · intro m n eq
    exact F.injective m n (root n) (eq ▸ addr m) (addr n)
  · exact fun m => F.marked m _ (addr m)
  · exact fun m n => F.links m n _ _ (addr m) (addr n)
  · intro x outside
    have no : ¬∃ m : Main k, Address G m x := by
      rintro ⟨m,h⟩; exact outside ⟨m,F.unique m _ _ (addr m) h⟩
    obtain ⟨hl,m,y,hm,edge⟩ := F.cover x no
    exact ⟨hl,m,(F.unique m _ _ hm (addr m)) ▸ edge⟩

theorem rel_symm {A B : RelCode k} (r : RelIso A B) : RelIso B A := by
  obtain ⟨f,g,lf,rg,rel⟩ := r
  refine ⟨g,f,rg,lf,fun s v => ?_⟩
  have h := (rel s (fun i => g (v i))).symm
  simpa only [rg] using h

theorem rel_trans {A B C : RelCode k} (r : RelIso A B) (s : RelIso B C) : RelIso A C := by
  obtain ⟨f,g,l,r,h⟩ := r
  obtain ⟨u,v,p,q,j⟩ := s
  exact ⟨u ∘ f,g ∘ v,fun x => (congrArg g (p _)).trans (l x),
    fun x => (congrArg u (r _)).trans (q x),fun a t => (h a t).trans (j a _)⟩

theorem iso_iff (A B : RelCode k) : RelIso A B ↔ GraphEq (encode A) (encode B) := by
  refine ⟨iso_forward,?_⟩
  rintro ⟨e⟩
  exact rel_trans (rel_symm (copyOfIso e).decoded_iso) (idCopy B).decoded_iso

/-- Both the recognition of a coded graph and its decoded theory are
    Borel. Invariance of the class permits the canonical re-enumeration
    of the underlying elements extracted from an arbitrary graph. -/
theorem range_iff (K : ModelClass) (G : Graph) :
    SatImage GraphEq (fun x : K.Carrier => encode x.val) (fun _ => True) G ↔
      Frame K.arity G ∧ K.models (decode K.arity G) := by
  constructor
  · rintro ⟨x,_,⟨e⟩⟩
    let c := copyOfIso e
    exact ⟨frame_of_copy c,K.invariant _ _ (rel_symm c.decoded_iso) x.property⟩
  · rintro ⟨frame,member⟩
    obtain ⟨c⟩ := copy_of_frame frame
    exact ⟨⟨_,member⟩,trivial,⟨c.toIso⟩⟩

end FaithfulBorel.GraphUniversal

namespace FaithfulBorel
open GraphUniversal

/-- Every invariant Borel class of structures in an arbitrary countable
    finitary relational language on the natural numbers faithfully
    reduces to isomorphism of simple, undirected graphs on the naturals. -/
theorem graphs_faithfullyBorelComplete : FaithfullyBorelComplete graphSpace GraphEq := by
  intro K
  refine ⟨fun x => encode x.val,⟨?_,fun x y => iso_iff _ _,?_⟩⟩
  · intro p hp
    exact ⟨fun a => p (encode a), encode_borel K.arity p hp,fun _ => Iff.rfl⟩
  · exact graphSpace.congr (graphSpace.inter (frame_borel K.arity) (decode_borel _ _ K.borel))
      (fun G => (range_iff K G).symm)

end FaithfulBorel
end

/-! ## Source module FullModelClassTheorem -/
section
namespace FaithfulBorel

/-- Every Borel isomorphism-invariant class of countable structures in a
countable finitary relational language faithfully reduces to Boolean algebra
isomorphism with Borel saturated image. -/
theorem booleanAlgebras_faithfullyBorelCompleteForModelClasses :
    FaithfullyBorelComplete baSpace BAEq :=
  booleanAlgebras_complete_of_graphUniversality graphs_faithfullyBorelComplete

end FaithfulBorel
end
