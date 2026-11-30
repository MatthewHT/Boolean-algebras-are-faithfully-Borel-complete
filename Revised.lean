import Std

/-!
# Faithful Borel completeness of countable Boolean algebras

This file formalizes the finite-embedding monoid and the reduction in Sections
3 and 4 of `faithfully-borel-complete.tex` by David Gonzalez, Matthew
Harrison-Trainor, Antonio Montalbán and Pierre Simon. Each embedding generator
has strictly increasing size. Touching generators compose at identical
labeled middle graphs. Errors have positive degree, and the empty word is zero.
Lean constructs the monoid as a quotient of finite words by the addition
rules and proves the label detection and cancellation facts used in Section 4.

Run `lean FaithfulBorel.lean` with Lean 4.15.0. Only Lean's standard library
is imported.

## Proof and scope

* `StrictPresentation.Detection.recover_remainder` extracts the actual
  labeled embedding filling the interval in a prefix equation.
* `FaithfulBorel.StrictForward.graphSumIso` proves preservation of
  isomorphism, and `FaithfulBorel.StrictLadder.strict_reflect` proves
  reflection by recovering coherent finite embeddings.
* `FaithfulBorel.exact_range_iff` proves that the Borel test from Lemma 4.4
  defines exactly the isomorphism saturation of the range. The test specifies
  the factor below the difference between successive prefix elements.
* The fixed factors used in the range test have Scott sentences by a
  construction and a countable back-and-forth proof included below.
* `FaithfulBorel.booleanAlgebras_faithfullyBorelComplete` combines the
  reduction with faithful Borel completeness of graphs and analytic separation.

The algebraic input is the rigid Ketonen theorem from Section 2. Its proof
via the Ketonen–Pierce construction is outside this file. The file applies
it to the strict monoid after proving countability, commutativity, and
conicality. The coding uses Boolean orders on the natural numbers and
countable finitary relational signatures.
-/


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
  simp only [readRaw, dif_pos hex]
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
  have mem (i : Nat) := enum_mem (valid_unbounded canonicalCatalog F graphPrefix) G p i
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
      simpa only [intervalBit, if_neg h'] using (L i (graphPrefix G i)).lower (mem i)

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
    rw [dif_pos h, wordCode_inj (Classical.choose_spec h)]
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
  have off {i : Nat} (h : i ≠ b) : s' i = s i := if_neg h
  have onB : s' b = mark := if_pos rfl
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
    simpa only [mark, dif_pos (u.map i).isLt] using hmap i
  · change P.lo ≤ b ∧ c ≤ P.hi ∧ (s' b).object = _ ∧ (s' c).object = _ ∧ _
    rw [onB, off (i := c) (by omega)]
    refine ⟨by omega, hr, rfl, hh, ?_⟩
    intro i
    change (s' b).color i.val = (s' c).color (v.map i).val
    rw [onB, off (i := c) (by omega)]
    have hi : i.val < b := i.isLt
    simp [mark, hi]

private theorem context_rule (P : Probe) (ctx : Word) {l r : Word} (h : Rule l r) :
    contextTest P ctx l ↔ contextTest P ctx r := by
  cases h with
  | swap g h =>
    simp only [contextTest, countAt, Nat.add_zero, accept_pair, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc, and_comm, and_left_comm, and_assoc]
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
  have hl : s f.lo = left := if_pos rfl
  have hr : s f.hi = right := if_neg (Nat.ne_of_gt f.strict)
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
  have first := accepts _ (List.mem_cons_self _ _)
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
      · simp [weightAt,bit,Nat.le_refl,hlt,h] at inc
    exact ⟨hlow,good.2.1,good.2.2.1,good.2.2.2.1⟩

/-- A non-error generator dividing a single arrow must be supported inside
    that arrow. This rules out every far-out summand of a finite prefix. -/
theorem divisor_bounds {f g : Arrow} (z : Presented) :
    label f = label g + z → f.lo ≤ g.lo ∧ g.hi ≤ f.hi := by
  refine Quotient.inductionOn z (fun w h => ?_)
  have eq : Related [.arrow f] (.arrow g :: w) := ofWord_eq_iff.mp h
  obtain ⟨_,s,_,hw⟩ := (test_invariant _ eq).mp (accepts_self f)
  have hg := hw (.arrow g) (List.mem_cons_self _ _)
  exact ⟨hg.1,hg.2.1⟩

/-- No error divides a single arrow in the strict presentation. -/
theorem error_not_divisor (f : Arrow) (n : Nat) (hn : 0 < n) (z : Presented) :
    label f ≠ error n hn + z := by
  refine Quotient.inductionOn z (fun w h => ?_)
  have eq : Related [.arrow f] (.error n hn :: w) := ofWord_eq_iff.mp h
  obtain ⟨_,s,_,hw⟩ := (test_invariant _ eq).mp (accepts_self f)
  exact hw (.error n hn) (List.mem_cons_self _ _)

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
    · exact ⟨g, List.mem_cons_self .., hg⟩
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
          have z := rest.valid g (by rw [e]; exact List.mem_cons_self ..)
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
decreasing_by simp [hword, remn]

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
    rcases outside with before | after
    · have hb : ¬ b ≤ cut := by omega
      have hc : ¬ c ≤ cut := by omega
      simp only [leftValue, leftAtom, Arrow.ofEmb, if_neg hb, if_neg hc, zero_add]
    · have hb : b ≤ cut := by omega
      simpa only [leftValue, leftAtom, Arrow.ofEmb, if_pos hb, if_pos after, add_zero] using key
  | mismatch _ _ _ _ _ => exact False.elim (vr _ (List.mem_cons_self _ _))
  | overlap _ _ _ _ => exact False.elim (vr _ (List.mem_cons_self _ _))
  | errorArrow _ _ _ => exact False.elim (vr _ (List.mem_cons_self _ _))
  | errorError _ _ _ _ => exact False.elim (vr _ (List.mem_cons_self _ _))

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
  simpa only [leftValue, leftAtom, if_pos hf, if_pos hg, if_neg ht', add_zero] using same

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
    rw [hp, intervalBit, if_neg h] at h₀
    exact (L _ _).antisymm (hv _ _) (F.zero_mem _ _) h₀ ((L _ _).lower (hv _ _))
  let pos (i : Nat) (h : a ≤ i ∧ i < b) : Fin (k+1) := ⟨i-a, by dsimp [b] at h; omega⟩
  have repos (i) (h : a ≤ i ∧ i < b) : a+(pos i h).val = i := Nat.add_sub_of_le h.1
  let extn (t : W.carrier) (i : Nat) : Nat := if h : a ≤ i ∧ i < b then (t (pos i h)).val else 0
  have here (j : Fin (k+1)) : a ≤ a+j.val ∧ a+j.val < b := by dsimp [b]; omega
  have extAt (t : W.carrier) (j : Fin (k+1)) : extn t (a+j.val) = (t j).val := by
    unfold extn
    rw [dif_pos (here j)]
    have hi : pos (a+j.val) (here j) = j := Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hi]
  have good (t : W.carrier) : Section (extn t) :=
    ⟨0,Or.inl rfl,b,fun i hi => by simp [extn,Nat.not_lt.mpr hi]⟩
  have mem (t : W.carrier) (i) : F.carrier i (graphPrefix G i) (extn t i) := by
    by_cases h : a ≤ i ∧ i < b
    · simp only [extn,dif_pos h]
      exact Eq.mp (congrArg (fun j => F.carrier j (graphPrefix G j) (t (pos i h)).val)
        (repos i h)) (t (pos i h)).property
    · simpa only [extn,dif_neg h] using F.zero_mem i (graphPrefix G i)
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
    · simpa only [intervalBit, if_pos h] using (L _ _).upper (mem t i)
    · simpa only [intervalBit, if_neg h, extn, dif_neg h] using (L _ _).refl (F.zero_mem i (graphPrefix G i))⟩
  apply fromOrder (principal_bounds A p) (window_bounds F L G a k) f g
  · intro x
    apply Subtype.ext
    apply present_inj F G
    funext i
    apply Subtype.ext
    change v (nm (f x)) i = v x.val i
    rw [hn]
    by_cases h : a ≤ i ∧ i < b
    · simp only [extn,dif_pos h]
      change v x.val (a+(pos i h).val) = _
      rw [repos i h]
    · simp only [extn,dif_neg h,outside x i h]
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
    simpa only [intervalBit, if_pos hs, if_pos ht] using (L _ _).refl (F.one_mem i (graphPrefix G i))
  · by_cases ht : c ≤ i ∧ i < d
    · simpa only [intervalBit, if_neg hs, if_pos ht] using (L _ _).lower (F.one_mem i (graphPrefix G i))
    · simpa only [intervalBit, if_neg hs, if_neg ht] using (L _ _).lower (F.zero_mem i (graphPrefix G i))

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
  simpa only [BAIso.symm, e.right_inv] using h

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
    simp only [readArrow, dif_pos h]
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
    exact fun ha => by simpa only [y,if_pos ha] using hyz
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
        simpa only [correct,exchange,if_neg hx,if_neg hy] using hp j before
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

private def pairCuts : Cuts := ⟨fun k => 2*k,rfl,fun _ => by dsimp; omega⟩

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
  rw [mixed, if_pos (show 2*k%2=0 by omega), mixed, if_neg (show ¬ (2*k+1)%2=0 by omega)]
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
    rw [mixed, if_pos (by decide : 0%2=0)]
    have eq : rise C 0 = inclusion C.limit (Nat.zero_le (C.n 1)) := emb_ext (fun i => Fin.elim0 i)
    rw [eq]
  | succ k =>
    have len : shiftCuts.predLength (k+1) = 1 := by unfold Cuts.predLength shiftCuts; dsimp; omega
    rw [len]
    change T.tag (.ofEmb (inclusion C.limit (a := _) (b := _) _) _) =
      T.tag (mixed C (2*k+1)) + T.tag (mixed C (2*k+1+1))
    rw [mixed, if_neg (show ¬ (2*k+1)%2=0 by omega), mixed, if_pos (show (2*k+1+1)%2=0 by omega)]
    rw [T.compose, fall_rise]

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
  | zero => simp only [finiteJoin, Nat.not_lt_zero, if_false, meet_comm A (C.coord i),
      meet_of_le A (zero_le A _)]
  | succ n ih =>
    rw [finiteJoin, dist, ih]
    by_cases eq : i = n
    · subst i
      rw [if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _), meet_comm,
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
    · rw [if_pos small]
      have eq : meet A (C.coord i) (neg A (C.P N)) = zero A := by
        have m := meet_le A (C.coord i) (neg A (C.P N))
        exact A.boolean.antisymm _ _ ((neg_spec A _).2 _ (A.boolean.trans _ _ _ m.1 (C.early small)) m.2)
          (zero_le A _)
      rw [eq, join_of_ge A (zero_le A _)]
    · have le : N ≤ i := Nat.le_of_not_lt small
      rw [if_neg small, meet_of_le A (C.late le), join_of_le A (zero_le A _), h i le]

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
  rw [StrictPresentation.label_compose, empty_ext (initial.prefixArrow.map.thenEmb v) last.prefixArrow.map]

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
    RangeClass.maximalIdeal (fun a b (_ : Unit) => (graphSum F L G).le a b)
      (fun a _ => bounded F L G a) () := by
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
  simp only [readStep, dif_pos ex]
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
def below {A : Collapse.Order} (C : CountableBoolean A) (p : A.carrier) : Collapse.Order where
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
  simp only [read,dif_pos h]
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
  rw [dif_pos h]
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
    simp only [separate,dif_pos hex] at hb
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
    simpa only [dif_pos i.isLt] using h i.val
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
theorem booleanAlgebras_faithfullyBorelComplete
    (rigidKetonen : KetonenInterface.RigidKetonen)
    (graphs : FaithfullyBorelComplete graphSpace GraphEq)
    (separation : ProjectionSeparation) : FaithfullyBorelComplete baSpace BAEq :=
  booleanAlgebras_faithfullyBorelComplete_of_rigidKetonen
    (KetonenInterface.onStrict rigidKetonen) ScottConstruction.scott_principle graphs separation

end FaithfulBorel
