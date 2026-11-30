import Std

/-!
# Faithful Borel completeness of countable Boolean algebras

This file accompanies a reading of Sections 3 and 4 of the supplied draft
by Gonzalez, Harrison-Trainor, Montalbán and Simon. It uses Lean 4.15.0
and its standard library. Run `lean FaithfulBorel.lean` to check it.

## Counterexample to the coding as written

`FaithfulBorel.LiteralCoding.literal_coding_counterexample` proves that the
prescribed map identifies the disjoint union of triangles and the disjoint
union of edges when the embedding rules include same-size identities. The
proof uses the direct-product law for the assigned Boolean factors. It is
independent of graph universality, analytic separation, and `Section4Data`.

Let u be an inclusion from a 6k-vertex prefix to the next 6k+6-vertex prefix
of either graph. It factors through two graphs U and V on 6k+2 vertices.
The two added vertices form an edge in U and are isolated in V. Each old
vertex has a neighbor, so U and V are nonisomorphic. By composition and
commutativity, adding the label of either intermediate identity to [u]
fixes [u]. By the mismatch rule the sum of those identities is E₀, hence
[u] + E₀ = [u]. At the target of u, the identities of the target and of the
edgeless graph of the same size also sum to E₀. Composing u with the first
and mismatching it with the second gives [u] + E₀ = E₆. Thus [u] = E₆.

The six-factor Boolean products in the two constructions are therefore
isomorphic at every block. Regrouping produces an isomorphism of their
one-point sums. One input graph contains a triangle and the other has none.
The obstruction concerns this coding. It leaves the general Boolean-algebra
completeness assertion open in this formalization.

## What the file proves

* `OnePoint.graphSum_borel` constructs Definition 4.1 for any fixed table
  of normalized nontrivial countable Boolean factors and proves measurability.
* `iso_iff_backAndForth` identifies exactly the finite-prefix coherence
  needed to recover a graph isomorphism.
* `candidateRange_borel` and `candidateRange_iso` prove the descriptive
  part of Lemma 4.4 for a family of closed infinitary block tests.
* `booleanAlgebras_faithfullyBorelComplete_of_section4` assembles the
  argument given an actual `Section4Data`, graph universality and analytic
  separation. Its arguments are displayed explicitly in its type.

The main positive declarations are in namespace `FaithfulBorel`.
The finite-graph calculations at the end use the composition rule on
identical middle graphs and the mismatch rule on nonisomorphic middle
graphs. They allow identity embeddings, which Section 3 includes when
read as quantifying over all finite induced embeddings.
-/


/-! ## Measurability in the coding spaces -/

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

/-! ## Coherent finite embeddings and their union -/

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

/-! ## Finite prefixes of a graph isomorphism -/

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

/-! ## Codes for graphs, Boolean algebras and countable model classes -/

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

/-! ## Definition 4.1 and its Borel measurability -/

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

/-! ## Regrouping finite consecutive products in one-point sums -/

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

private def applyBlocks {A B : Family} {P Q : Partition} (m : BlockMap A P B Q)
    (s : Stream A) : Stream B :=
  assemble Q (fun b => m.map b (restrictTo P s b))

private theorem restrict_apply {A B : Family} {P Q : Partition} (m : BlockMap A P B Q)
    (s : Stream A) (b : Nat) : restrictTo Q (applyBlocks m s) b = m.map b (restrictTo P s b) :=
  restrict_assemble _ _ _

private theorem same_tail {A B : Family} {P Q : Partition} (m : BlockMap A P B Q)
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

private theorem reverse_apply {A B : Family} {P Q : Partition} (m : BlockMap A P B Q)
    (r : BlockMap B Q A P) (hr : ∀ b t, r.map b (m.map b t) = t) (s : Stream A) :
    applyBlocks r (applyBlocks m s) = s := by
  funext i
  change r.map (P.block i) (restrictTo Q (applyBlocks m s) _) ⟨i,rfl⟩ = _
  rw [restrict_apply, hr]
  rfl

private def streamLe (A : Family) (s t : Stream A) := ∀ i, A.le i (s i).val (t i).val

private theorem streamLe_iff {A : Family} (P : Partition) (s t : Stream A) :
    streamLe A s t ↔ ∀ b, blockLe A P b (restrictTo P s b) (restrictTo P t b) :=
  ⟨fun h _ i => h i.val, fun h i => h (P.block i) ⟨i,rfl⟩⟩

private theorem apply_order {A B : Family} {P Q : Partition} (m : BlockIso A P B Q)
    (s t : Stream A) : streamLe A s t ↔ streamLe B (applyBlocks m.forward s) (applyBlocks m.forward t) := by
  rw [streamLe_iff P, streamLe_iff Q]
  apply forall_congr'
  intro b
  rw [restrict_apply, restrict_apply]
  exact m.order_iff b _ _

private noncomputable def present (F : Factors) (G : Graph) (i : Nat) : Stream (family F G) :=
  fun n => ⟨canonicalCatalog.val (index canonicalCatalog F graphPrefix G i) n,
    enum_mem (valid_unbounded canonicalCatalog F graphPrefix) G i n⟩

private theorem present_inj (F : Factors) (G : Graph) {i j : Nat} (h : present F G i = present F G j) :
    i = j := by
  apply enum_injective (valid_unbounded canonicalCatalog F graphPrefix) G
  apply canonicalCatalog.unique
  exact funext (fun n => congrArg Subtype.val (congrFun h n))

private theorem present_onto (F : Factors) (G : Graph) (s : Stream (family F G))
    (hs : Section (fun n => (s n).val)) : ∃ i, present F G i = s := by
  obtain ⟨i, hi, _⟩ := section_has_unique_name canonicalCatalog F graphPrefix G _ hs (fun n => (s n).property)
  exact ⟨i, funext (fun n => Subtype.ext (congrFun hi n))⟩

private theorem present_tail (F : Factors) (G : Graph) (i : Nat) :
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

/-! ## A finite support bound for the reverse implication -/

namespace FaithfulBorel.OnePoint

/-- The characteristic section of the interval of stages [a,b). -/
private def intervalBit (a b i : Nat) := if a ≤ i ∧ i < b then 1 else 0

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

private theorem intervalTop_at (F : Factors) (G : Graph) (a b n : Nat) :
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

/-! ## Stable complements and cancellation of a separated label -/

namespace FaithfulBorel

/-- A tag in a separate interval can be cancelled whenever each normal
    form appends the same final part. These two normal-form equations are
    hypotheses about the proposed finite-embedding monoid. -/
theorem cancel_separated_tag {M Part : Type} [Add M]
    (normal : M → List Part)
    (detect : ∀ {x y}, normal x = normal y → x = y)
    (x y t : M) (tag : Part)
    (nx : normal (x + t) = normal x ++ [tag])
    (ny : normal (y + t) = normal y ++ [tag])
    (h : x + t = y + t) : x = y := by
  apply detect
  have hx : normal x ++ [tag] = normal y ++ [tag] := nx.symm.trans ((congrArg normal h).trans ny)
  simpa using hx

/-- The stable-factor calculation needed to recover the composites in
    Lemma 4.3. Here A is intended to be the isomorphism classes of
    Boolean algebras, with addition given by product. D and E are the
    two successive complementary factors. The only stable-factor
    equations needed use t and b + t as stabilizers. -/
theorem labels_compose_of_stable_factors {M A : Type} [Add M] [Add A]
    (labelAssoc : ∀ a b c : M, (a + b) + c = a + (b + c))
    (productAssoc : ∀ u v w : A, (u + v) + w = u + (v + w))
    (realize : M → A)
    (product : ∀ u v, realize (u + v) = realize u + realize v)
    (reflectsLabels : ∀ {u v}, realize u = realize v → u = v)
    (a b c t : M) (D E : A)
    (wholeBlock : D + E = realize c)
    (firstFactor : D + realize (b + t) = realize (a + (b + t)))
    (secondFactor : E + realize t = realize (b + t))
    (cancelTag : c + t = (a + b) + t → c = a + b) :
    c = a + b := by
  apply cancelTag
  apply reflectsLabels
  calc
    realize (c + t) = realize c + realize t := product _ _
    _ = (D + E) + realize t := congrArg (fun r => r + realize t) wholeBlock.symm
    _ = D + (E + realize t) := productAssoc _ _ _
    _ = D + realize (b + t) := congrArg (fun r => D + r) secondFactor
    _ = realize (a + (b + t)) := firstFactor
    _ = realize ((a + b) + t) := congrArg realize (labelAssoc a b t).symm

end FaithfulBorel

/-! ## Fixed infinitary tests on principal factors -/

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

/-! ## The candidate range in Lemma 4.4 -/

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

/-! ## The maximal ideal test -/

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

/-! ## Constructing a cofinal chain inside the candidate class -/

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

/-! ## Composition through the class of countable graphs -/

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

/-! ## The conditional theorem and its structural hypotheses -/

namespace FaithfulBorel

/-- Lemma 4.4's test, when each prefix label is represented by a fixed
    infinitary sentence in the language of Boolean order. -/
def candidateRange (sentences : Nat → ScottTests.OrderFormula 0)
    (extendsPrefix : Nat → Nat → Prop) : BACode → Prop :=
  RangeClass.candidate (fun a b A => A.le a b) (ScottTests.block sentences) extendsPrefix

theorem candidateRange_borel (sentences : Nat → ScottTests.OrderFormula 0)
    (extendsPrefix : Nat → Nat → Prop) : baSpace.measurable (candidateRange sentences extendsPrefix) :=
  RangeClass.candidate_measurable baSpace _ _ _ measurable_order (ScottTests.block_measurable sentences)

theorem candidateRange_iso (sentences : Nat → ScottTests.OrderFormula 0)
    (extendsPrefix : Nat → Nat → Prop) {A B : BACode} (e : BAIso A B) :
    candidateRange sentences extendsPrefix A ↔ candidateRange sentences extendsPrefix B :=
  RangeClass.candidate_congr _ _ _ e.f (fun b => ⟨e.g b, e.right_inv b⟩)
    e.order_iff (ScottTests.block_iso sentences e)

/-- Open inputs about the proposed coding. The factor table is indexed by
    the stage n and the finite adjacency table on [n+1]. Its intended entries
    are the rigid Ketonen factors. The finite graph labels, extension relation,
    and Scott sentences must be chosen together with this table.

    A value of this structure is needed to apply the closing theorem.
    Its existence is not established in this file. -/
structure Section4Data where
  factors : OnePoint.Factors
  laws : OnePoint.FactorLaws factors
  sentence : Nat → ScottTests.OrderFormula 0
  extendsPrefix : Nat → Nat → Prop
  /-- Lemma 4.2. Split the two sequences of factors through a common
      alternating sequence using isomorphisms of finite block products. -/
  splitBlocks : ∀ {G H}, BackAndForth G H →
    Nonempty (Regroup.CommonRefinement (Regroup.family factors G) (Regroup.family factors H))
  /-- Lemma 4.3. The recovered finite graph embeddings must satisfy both
      composite identities. -/
  recover : ∀ {G H}, BAIso (OnePoint.graphSum factors laws G) (OnePoint.graphSum factors laws H) →
    Nonempty (BackAndForth G H)
  /-- Lemma 4.4, Claim 3, restricted to the actual outputs of the map. -/
  imagePasses : ∀ G, candidateRange sentence extendsPrefix (OnePoint.graphSum factors laws G)
  /-- Lemma 4.4, Claim 2. Identify the relative complements along the cofinal
      prefix chain and realize the resulting algebra as an output. -/
  reconstruct : ∀ A, candidateRange sentence extendsPrefix A →
    RangeClass.PrefixChain A (ScottTests.block sentence) extendsPrefix →
    ∃ G, BAEq (OnePoint.graphSum factors laws G) A

/-- Definition 4.1 gives a faithful Borel reduction once the four structural
    obligations above have been proved for a single choice of factor data. -/
theorem graph_reduction_of_section4 (d : Section4Data) :
    IsFaithfulReduction graphSpace baSpace GraphEq BAEq (OnePoint.graphSum d.factors d.laws) := by
  refine ⟨OnePoint.graphSum_borel _ _, ?_, ?_⟩
  · intro G H
    constructor
    · rintro ⟨i⟩
      obtain ⟨w⟩ := d.splitBlocks (backAndForth_of_iso i)
      exact ⟨w.iso d.laws d.laws⟩
    · rintro ⟨e⟩
      exact (iso_iff_backAndForth G H).mpr (d.recover e)
  · apply baSpace.congr (candidateRange_borel d.sentence d.extendsPrefix)
    intro A
    constructor
    · intro h
      obtain ⟨G, i⟩ := d.reconstruct A h (RangeClass.cofinalPrefixesOfCandidate h)
      exact ⟨G, trivial, i⟩
    · rintro ⟨G, _, ⟨i⟩⟩
      exact (candidateRange_iso _ _ i).mp (d.imagePasses G)

/-- Conditional version of Theorem 1.1. The first two arguments are standard
    descriptive-set-theoretic inputs. The third contains the manuscript-specific
    construction and proof obligations. -/
theorem booleanAlgebras_faithfullyBorelComplete_of_section4
    (graphs : FaithfullyBorelComplete graphSpace GraphEq)
    (separation : ProjectionSeparation) (d : Section4Data) :
    FaithfullyBorelComplete baSpace BAEq :=
  completeness_of_graph_reduction graphs separation (graph_reduction_of_section4 d)

end FaithfulBorel

/-! ## Why coherence matters in Lemma 4.3 -/

/-!
# A check on the back-and-forth step of Lemma 4.3

In each direction there can be induced embeddings of every initial segment
into the next initial segment of the other graph, even when the two graphs
are nonisomorphic. The example is a perfect matching and a perfect matching
with one additional isolated vertex. No Boolean-algebra isomorphism is
asserted by this example.
-/

namespace PrefixCounterexample

abbrev EdgeRelation := Nat → Nat → Prop

/-- The two vertices numbered `2k` and `2k+1` form the `k`th edge. -/
def matching (i j : Nat) : Prop := i / 2 = j / 2 ∧ i ≠ j

/-- Add the isolated vertex zero and shift the matching up by one. -/
def withIsolated : EdgeRelation
  | i + 1, j + 1 => matching i j
  | _, _ => False

def Simple (E : EdgeRelation) : Prop :=
  (∀ x, ¬ E x x) ∧ (∀ x y, E x y → E y x)

theorem matching_simple : Simple matching := by
  exact ⟨fun _ h => h.2 rfl, fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩

theorem withIsolated_simple : Simple withIsolated := by
  constructor
  · intro x
    cases x with
    | zero => exact id
    | succ n => exact matching_simple.1 n
  · intro x y h
    cases x <;> cases y <;> first | exact False.elim h | exact matching_simple.2 _ _ h

def PrefixEmbeds (E F : EdgeRelation) (m n : Nat) : Prop :=
  ∃ f : Fin m → Fin n,
    (∀ x y, f x = f y → x = y) ∧
    ∀ x y, E x.val y.val ↔ F (f x).val (f y).val

def Isomorphic (E F : EdgeRelation) : Prop :=
  ∃ f : Nat → Nat,
    (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y) ∧
    ∀ x y, E x y ↔ F (f x) (f y)

private def backward : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

private theorem backward_embedding (i j : Nat) :
    withIsolated i j ↔ matching (backward i) (backward j) := by
  cases i <;> cases j <;> simp [withIsolated, backward, matching] <;> omega

private theorem backward_injective (i j : Nat) (h : backward i = backward j) :
    i = j := by
  cases i <;> cases j <;> simp_all [backward]

theorem forward_prefix (n : Nat) : PrefixEmbeds matching withIsolated n (n + 1) := by
  refine ⟨fun x => ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩, ?_, fun _ _ => Iff.rfl⟩
  intro x y h
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))

theorem backward_prefix (n : Nat) : PrefixEmbeds withIsolated matching n (n + 1) := by
  have bound (x : Fin n) : backward x.val < n + 1 := by
    have lt := x.isLt
    cases h : x.val <;> simp [backward] <;> omega
  refine ⟨fun x => ⟨backward x.val, bound x⟩, ?_, fun x y => backward_embedding x.val y.val⟩
  intro x y h
  exact Fin.ext (backward_injective x.val y.val (congrArg Fin.val h))

private theorem has_partner (i : Nat) : ∃ j, matching i j := by
  by_cases even : i % 2 = 0
  · exact ⟨i + 1, by unfold matching; omega⟩
  · exact ⟨i - 1, by unfold matching; omega⟩

theorem not_isomorphic : ¬ Isomorphic matching withIsolated := by
  rintro ⟨f, _, onto, edges⟩
  obtain ⟨i, hi⟩ := onto 0
  obtain ⟨j, hj⟩ := has_partner i
  have h := (edges i j).mp hj
  rw [hi] at h
  exact h

/-- In particular, one can alternate the cuts `0,1,2,3,…` in Lemma 4.3.
Compatibility of successive maps needs a separate argument. -/
theorem alternating_prefixes_do_not_suffice :
    (∀ n, PrefixEmbeds matching withIsolated n (n + 1)) ∧
    (∀ n, PrefixEmbeds withIsolated matching n (n + 1)) ∧
    ¬ Isomorphic matching withIsolated :=
  ⟨forward_prefix, backward_prefix, not_isomorphic⟩

end PrefixCounterexample

/-! ## A collision of marked finite embeddings -/

/-!
Section 3 allows a triple for every finite induced embedding, including
automorphisms. For a code respecting composition, commutativity then forces
distinct embedding types to have equal codes. Restricting the generators to
strict size increases changes this premise.
-/
namespace ZeroLength

structure Graph (n : Nat) where
  edge : Fin n → Fin n → Prop
  symm : ∀ i j, edge i j → edge j i
  loopless : ∀ i, ¬ edge i i

def emptyGraph (n : Nat) : Graph n where
  edge := fun _ _ => False
  symm := fun _ _ h => h
  loopless := fun _ h => h

/-- Its sole edge is between vertices 1 and 3. -/
def targetGraph : Graph 4 where
  edge i j := (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)
  symm := by decide
  loopless := by decide

structure Emb {m n : Nat} (G : Graph m) (H : Graph n) where
  map : Fin m → Fin n
  injective : ∀ i j, map i = map j → i = j
  induced : ∀ i j, G.edge i j ↔ H.edge (map i) (map j)

def Emb.thenEmb {a b c : Nat} {F : Graph a} {G : Graph b} {H : Graph c}
    (u : Emb F G) (v : Emb G H) : Emb F H where
  map i := v.map (u.map i)
  injective := fun i j h => u.injective i j (v.injective _ _ h)
  induced := fun i j => (u.induced i j).trans (v.induced _ _)

def swap01 : Emb (emptyGraph 3) (emptyGraph 3) where
  map i := if i = 0 then 1 else if i = 1 then 0 else 2
  injective := by decide
  induced := fun _ _ => Iff.rfl

def swap12 : Emb (emptyGraph 3) (emptyGraph 3) where
  map i := if i = 0 then 0 else if i = 1 then 2 else 1
  injective := by decide
  induced := fun _ _ => Iff.rfl

def selectZero : Emb (emptyGraph 1) (emptyGraph 3) where
  map := fun _ => 0
  injective := by decide
  induced := fun _ _ => Iff.rfl

def includeThree : Emb (emptyGraph 3) targetGraph where
  map i := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  injective := fun _ _ h => Fin.ext (congrArg (fun z : Fin 4 => z.val) h)
  induced := by unfold emptyGraph targetGraph; decide

abbrev firstCycle := swap01.thenEmb swap12
abbrev secondCycle := swap12.thenEmb swap01

theorem cycles_differ : firstCycle ≠ secondCycle := by
  intro h
  have same := congrArg (fun (e : Emb (emptyGraph 3) (emptyGraph 3)) => e.map 0) h
  exact (by decide : firstCycle.map 0 ≠ secondCycle.map 0) same

abbrev isolatedMark := (selectZero.thenEmb firstCycle).thenEmb includeThree
abbrev incidentMark := (selectZero.thenEmb secondCycle).thenEmb includeThree

/-- Even a graph embedding of the target into itself cannot take the
incident mark to the isolated mark. The source has only one vertex. -/
theorem marks_inequivalent (e : Emb targetGraph targetGraph) :
    e.map (incidentMark.map 0) ≠ isolatedMark.map 0 := by
  intro h
  have hasEdge : targetGraph.edge (incidentMark.map 0) 3 := by unfold targetGraph; decide
  have imageEdge := (e.induced _ _).mp hasEdge
  rw [h] at imageEdge
  have isolated : ∀ z, ¬ targetGraph.edge (isolatedMark.map 0) z := by unfold targetGraph; decide
  exact isolated _ imageEdge

/-- Only composition and commutativity are needed for the collision. -/
structure Code (M : Type) [Add M] where
  label : {a b : Nat} → {F : Graph a} → {G : Graph b} → Emb F G → M
  compose : ∀ {a b c : Nat} {F : Graph a} {G : Graph b} {H : Graph c}
    (u : Emb F G) (v : Emb G H), label (u.thenEmb v) = label u + label v

section
variable {M : Type} [Add M] (code : Code M) (comm : ∀ x y : M, x + y = y + x)
include comm

theorem cycle_codes_equal : code.label firstCycle = code.label secondCycle := by
  exact (code.compose swap01 swap12).trans
    ((comm _ _).trans (code.compose swap12 swap01).symm)

/-- The two maps from the singleton into the three-vertex edgeless graph
send its vertex to different labels and receive the same code. -/
theorem singleton_collision :
    (selectZero.thenEmb firstCycle).map 0 ≠ (selectZero.thenEmb secondCycle).map 0 ∧
    code.label (selectZero.thenEmb firstCycle) = code.label (selectZero.thenEmb secondCycle) := by
  refine ⟨by decide, ?_⟩
  rw [code.compose selectZero firstCycle, code.compose selectZero secondCycle, cycle_codes_equal code comm]

/-- Distinct isomorphism types of strictly size-increasing *marked*
embeddings collide too, by postcomposing into the four-vertex target. -/
theorem marked_codes_equal : code.label incidentMark = code.label isolatedMark := by
  exact (code.compose _ includeThree).trans <| ((congrArg (fun t => t + code.label includeThree)
    (singleton_collision code comm).2.symm).trans (code.compose _ includeThree).symm)

end
end ZeroLength

/-! ## The error label forced by two factorizations -/

/-!
The mismatch relation of Section 3 strengthens the obstruction from
equal-size embeddings. Two nonisomorphic intermediates of the same size
force a composite to absorb the zero-length error. Under a mismatch at
its endpoint, its label then equals the error for its entire length.
-/
namespace ZeroLength

def GraphIsoAt {b : Nat} (U V : Graph b) : Prop :=
  ∃ e : Emb U V, ∀ y, ∃ x, e.map x = y

def Emb.ident {b : Nat} (U : Graph b) : Emb U U where
  map := id
  injective := fun _ _ h => h
  induced := fun _ _ => Iff.rfl

theorem Emb.then_ident {a b : Nat} {F : Graph a} {H : Graph b} (u : Emb F H) :
    u.thenEmb (Emb.ident H) = u := by cases u; rfl

theorem Emb.then_assoc {a b c d : Nat} {F : Graph a} {U : Graph b}
    {V : Graph c} {H : Graph d} (p : Emb F U) (q : Emb U V) (r : Emb V H) :
    (p.thenEmb q).thenEmb r = p.thenEmb (q.thenEmb r) := rfl

def FactorsThrough {a b c : Nat} {F : Graph a} {H : Graph c}
    (u : Emb F H) (U : Graph b) : Prop :=
  ∃ (p : Emb F U) (q : Emb U H), p.thenEmb q = u

/-- Only two of the paper's sum rules are needed: composition at equal
middle graphs, and an error at nonisomorphic middle graphs of the same size. -/
structure MismatchCode (M : Type) [Add M] extends Code M where
  err : Nat → M
  mismatch : ∀ {a b c : Nat} {F : Graph a} {U V : Graph b} {H : Graph c}
    (p : Emb F U) (q : Emb V H), ¬ GraphIsoAt U V → label p + label q = err (c - a)

section
variable {M : Type} [Add M] (C : MismatchCode M)
variable (comm : ∀ x y : M, x + y = y + x)
variable (assoc : ∀ x y z : M, (x + y) + z = x + (y + z))

private theorem label_add_endpoint {a b : Nat} {F : Graph a} {U : Graph b} (p : Emb F U) :
    C.label p + C.label (Emb.ident U) = C.label p :=
  (C.compose p (Emb.ident U)).symm.trans (congrArg _ p.then_ident)

include comm assoc in
theorem label_add_intermediate {a b c : Nat} {F : Graph a} {H : Graph c}
    (u : Emb F H) (U : Graph b) (hU : FactorsThrough u U) :
    C.label u + C.label (Emb.ident U) = C.label u := by
  obtain ⟨p, q, rfl⟩ := hU
  calc
    C.label (p.thenEmb q) + C.label (Emb.ident U) =
        C.label p + (C.label q + C.label (Emb.ident U)) := by rw [C.compose, assoc]
    _ = C.label p + (C.label (Emb.ident U) + C.label q) := by
      rw [comm (C.label q) (C.label (Emb.ident U))]
    _ = C.label (p.thenEmb q) := by
      rw [← assoc, label_add_endpoint, C.compose]

private theorem mismatched_identities {b : Nat} (U V : Graph b)
    (h : ¬ GraphIsoAt U V) : C.label (Emb.ident U) + C.label (Emb.ident V) = C.err 0 := by
  simpa using C.mismatch (Emb.ident U) (Emb.ident V) h

include comm assoc in
theorem label_add_zero_error {a b c : Nat} {F : Graph a} {H : Graph c}
    (u : Emb F H) (U V : Graph b) (hU : FactorsThrough u U) (hV : FactorsThrough u V)
    (hUV : ¬ GraphIsoAt U V) : C.label u + C.err 0 = C.label u := by
  rw [← mismatched_identities C U V hUV, ← assoc,
      label_add_intermediate C comm assoc u U hU, label_add_intermediate C comm assoc u V hV]

include assoc in
/-- Replacing the identity at the target by two mismatched identities
turns a zero-length error into the error for the length of the embedding. -/
theorem label_add_zero_error_at_endpoint {a c : Nat} {F : Graph a} {H : Graph c}
    (u : Emb F H) (H' : Graph c) (hH : ¬ GraphIsoAt H H') :
    C.label u + C.err 0 = C.err (c - a) := by
  rw [← mismatched_identities C H H' hH, ← assoc, label_add_endpoint]
  exact C.mismatch u (Emb.ident H') hH

include comm assoc in
theorem label_eq_error_of_two_factorizations {a b c : Nat} {F : Graph a} {H : Graph c}
    (u : Emb F H) (U V : Graph b) (H' : Graph c)
    (hU : FactorsThrough u U) (hV : FactorsThrough u V)
    (hUV : ¬ GraphIsoAt U V) (hH : ¬ GraphIsoAt H H') :
    C.label u = C.err (c - a) :=
  (label_add_zero_error C comm assoc u U V hU hV hUV).symm.trans
    (label_add_zero_error_at_endpoint C assoc u H' hH)

include comm assoc in
theorem label_eq_error_of_commuting_square {a b c : Nat}
    {F : Graph a} {U V : Graph b} {H : Graph c}
    (p : Emb F U) (q : Emb U H) (r : Emb F V) (s : Emb V H)
    (square : r.thenEmb s = p.thenEmb q)
    (H' : Graph c) (hUV : ¬ GraphIsoAt U V) (hH : ¬ GraphIsoAt H H') :
    C.label (p.thenEmb q) = C.err (c - a) :=
  label_eq_error_of_two_factorizations C comm assoc (p.thenEmb q) U V H'
    ⟨p, q, rfl⟩ ⟨r, s, square⟩ hUV hH

end
end ZeroLength

/-! ## Finite restrictions and their labels -/

namespace ZeroLength

def restrict (G : FaithfulBorel.Graph) (n : Nat) : Graph n where
  edge i j := G.adj i.val j.val
  symm := fun _ _ h => G.symm h
  loopless := fun i => G.loopless i.val

def inc (G : FaithfulBorel.Graph) {m n : Nat} (h : m ≤ n) :
    Emb (restrict G m) (restrict G n) where
  map i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  injective := fun _ _ e => Fin.ext (congrArg (fun x : Fin n => x.val) e)
  induced := fun _ _ => Iff.rfl

theorem inc_comp (G : FaithfulBorel.Graph) {a b c : Nat} (h : a ≤ b) (k : b ≤ c) :
    (inc G h).thenEmb (inc G k) = inc G (Nat.le_trans h k) := rfl

def stepLabel {M : Type} [Add M] (C : MismatchCode M) (G : FaithfulBorel.Graph) (n : Nat) :=
  C.label (inc G (Nat.le_succ n))

end ZeroLength

/-! ## Two nonisomorphic graphs with identical six-stage labels -/

namespace PositiveExamples

open ZeroLength

/-- Consecutive blocks of d vertices are complete, without edges between blocks. -/
def groups (d : Nat) : FaithfulBorel.Graph where
  adj i j := i / d = j / d ∧ i ≠ j
  symm := fun h => ⟨h.1.symm, Ne.symm h.2⟩
  loopless := fun _ h => h.2 rfl

abbrev triples := groups 3
abbrev pairs := groups 2

theorem not_isomorphic : ¬ FaithfulBorel.GraphEq triples pairs := by
  rintro ⟨e⟩
  have h01 := (e.map_adj 0 1).mp (by unfold triples groups; decide)
  have h12 := (e.map_adj 1 2).mp (by unfold triples groups; decide)
  have h02 := (e.map_adj 0 2).mp (by unfold triples groups; decide)
  change _ / 2 = _ / 2 ∧ _ ≠ _ at h01 h12 h02
  omega

abbrev chunk (G : FaithfulBorel.Graph) (k : Nat) :=
  inc G (show 6*k ≤ 6*(k+1) by omega)

/-- One intermediate takes the first two new vertices. The other replaces
    the second new vertex by the fourth, which belongs to a different clique. -/
private def sample (gap : Bool) (k x : Nat) :=
  if gap = true ∧ x = 6*k+1 then 6*k+3 else x

private def middle (G : FaithfulBorel.Graph) (k : Nat) (gap : Bool) : Graph (6*k+2) where
  edge i j := G.adj (sample gap k i.val) (sample gap k j.val)
  symm := fun _ _ h => G.symm h
  loopless := fun _ => G.loopless _

private def firstLeg (G : FaithfulBorel.Graph) (k : Nat) (gap : Bool) :
    Emb (restrict G (6*k)) (middle G k gap) where
  map i := ⟨i.val, by omega⟩
  injective := fun _ _ h => Fin.ext (congrArg (fun z : Fin (6*k+2) => z.val) h)
  induced i j := by
    have hi : i.val ≠ 6*k+1 := by omega
    have hj : j.val ≠ 6*k+1 := by omega
    simp [restrict, middle, sample, hi, hj]

private def secondLeg (G : FaithfulBorel.Graph) (k : Nat) (gap : Bool) :
    Emb (middle G k gap) (restrict G (6*(k+1))) where
  map i := ⟨sample gap k i.val, by unfold sample; split <;> omega⟩
  injective i j h := by
    have he : sample gap k i.val = sample gap k j.val := congrArg Fin.val h
    apply Fin.ext
    unfold sample at he
    split at he <;> (try split at he) <;> omega
  induced _ _ := Iff.rfl

private theorem emb_ext {n m} {G : Graph n} {H : Graph m} {e f : Emb G H}
    (h : ∀ i, e.map i = f.map i) : e = f := by
  cases e
  cases f
  cases funext h
  rfl

private theorem passes (G : FaithfulBorel.Graph) (k : Nat) (gap : Bool) :
    FactorsThrough (chunk G k) (middle G k gap) := by
  refine ⟨firstLeg G k gap, secondLeg G k gap, emb_ext (fun i => Fin.ext ?_)⟩
  change sample gap k i.val = i.val
  have hi : i.val ≠ 6*k+1 := by omega
  simp [sample, hi]

private theorem has_neighbor (d k : Nat) (hd : d = 2 ∨ d = 3) (i : Fin (6*k+2)) :
    ∃ j, (middle (groups d) k false).edge i j := by
  have existPartner : ∃ y, y < 6*k+2 ∧ i.val / d = y / d ∧ i.val ≠ y := by
    by_cases hz : i.val % d = 0
    · refine ⟨i.val+1, ?_⟩
      rcases hd with rfl | rfl <;> omega
    · refine ⟨i.val-1, ?_⟩
      rcases hd with rfl | rfl <;> omega
  obtain ⟨y, hy, hq, hn⟩ := existPartner
  exact ⟨⟨y,hy⟩, by simpa [middle, groups, sample] using And.intro hq hn⟩

private theorem gap_isolated (d k : Nat) (hd : d = 2 ∨ d = 3) :
    ∃ i, ∀ j, ¬ (middle (groups d) k true).edge i j := by
  refine ⟨⟨6*k+1, by omega⟩, ?_⟩
  intro j he
  change sample true k (6*k+1) / d = sample true k j.val / d ∧
    sample true k (6*k+1) ≠ sample true k j.val at he
  by_cases hj : j.val = 6*k+1
  · simp [sample, hj] at he
  · simp [sample, hj] at he
    rcases hd with rfl | rfl <;> omega

private theorem middles_differ (d k : Nat) (hd : d = 2 ∨ d = 3) :
    ¬ GraphIsoAt (middle (groups d) k false) (middle (groups d) k true) := by
  rintro ⟨e, onto⟩
  obtain ⟨b,hb⟩ := gap_isolated d k hd
  obtain ⟨i, hi⟩ := onto b
  obtain ⟨j,hj⟩ := has_neighbor d k hd i
  exact hb _ (hi ▸ (e.induced i j).mp hj)

private theorem endpoint_different (d k : Nat) (hd : d = 2 ∨ d = 3) :
    ¬ GraphIsoAt (restrict (groups d) (6*(k+1))) (emptyGraph (6*(k+1))) := by
  rintro ⟨e, _⟩
  let x : Fin (6*(k+1)) := ⟨0, by omega⟩
  let y : Fin (6*(k+1)) := ⟨1, by omega⟩
  have edge : (restrict (groups d) (6*(k+1))).edge x y := by
    change 0 / d = 1 / d ∧ (0 : Nat) ≠ 1
    rcases hd with rfl | rfl <;> decide
  exact (e.induced x y).mp edge

/-- Every six-stage chunk of each example collapses to the same error label. -/
theorem chunk_label {M : Type} [Add M] (C : MismatchCode M)
    (comm : ∀ x y : M, x + y = y + x) (assoc : ∀ x y z : M, (x+y)+z=x+(y+z))
    (d k : Nat) (hd : d = 2 ∨ d = 3) :
    C.label (chunk (groups d) k) = C.err 6 := by
  have h := label_eq_error_of_two_factorizations C comm assoc (chunk (groups d) k)
    _ _ _ (passes _ _ false) (passes _ _ true) (middles_differ d k hd) (endpoint_different d k hd)
  simpa only [show 6*(k+1)-6*k = 6 by omega] using h

end PositiveExamples

/-! ## Realizing a finite sum of labels by a product of factors -/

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

private def window (A : Family) (start k : Nat) : Order where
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
private def realizeWindow {M : Type} [Add M] (B : M → Order)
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

private def blockOrder (A : Family) (P : Partition) (b : Nat) : Order where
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

/-! ## Counterexample to isomorphism reflection for the literal map -/

namespace FaithfulBorel.LiteralCoding
open ZeroLength OnePoint Collapse

private def intervalLabel {M : Type} [Add M] (C : MismatchCode M)
    (G : FaithfulBorel.Graph) (a b : Nat) : M :=
  if h : a ≤ b then C.label (inc G h) else C.err 0

/-- Finite induction on a nonempty interval. Its stage labels sum to the
    label of the single induced inclusion over the entire interval. -/
theorem blockLabel_eq_inclusion {M : Type} [Add M] (C : MismatchCode M)
    (G : FaithfulBorel.Graph) (a : Nat) (k : Nat) :
    blockLabel (stepLabel C G) a k = C.label (inc G (show a ≤ a + k + 1 by omega)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change blockLabel (stepLabel C G) a k + C.label (inc G (Nat.le_succ (a+k+1))) = _
    rw [ih]
    exact (C.compose _ _).symm

private theorem six_steps {M : Type} [Add M] (C : MismatchCode M)
    (comm : ∀ x y : M, x+y=y+x) (assoc : ∀ x y z : M, (x+y)+z=x+(y+z))
    (d b : Nat) (hd : d=2 ∨ d=3) :
    blockLabel (stepLabel C (PositiveExamples.groups d)) (b*(5+1)) 5 = C.err 6 := by
  let G := PositiveExamples.groups d
  have toInterval : ∀ a, blockLabel (stepLabel C G) a 5 = intervalLabel C G a (a+5+1) := by
    intro a
    simpa only [intervalLabel, dif_pos (show a ≤ a+5+1 by omega)] using blockLabel_eq_inclusion C G a 5
  rw [toInterval, show b*(5+1) = 6*b by omega, show 6*b+5+1 = 6*(b+1) by omega]
  simpa only [intervalLabel, dif_pos (show 6*b ≤ 6*(b+1) by omega)] using
    PositiveExamples.chunk_label C comm assoc d b hd

/-- The literal Section 3 rules identify the output algebras of two
    nonisomorphic graphs. `C` need only respect composition at identical
    middle objects and the mismatch rule at nonisomorphic middle objects.
    `plus` is the direct-product law of the Boolean factor realization.
    `stage` identifies the normalized one-point-sum coordinates with the
    Boolean factors specified by the one-step embedding labels.

    The witnesses are countably many disjoint triangles and countably many
    disjoint edges. The proof groups both one-point sums six factors at a time. -/
theorem literal_coding_counterexample {M : Type} [Add M] (C : MismatchCode M)
    (comm : ∀ x y : M, x+y=y+x) (assoc : ∀ x y z : M, (x+y)+z=x+(y+z))
    (B : M → Collapse.Order)
    (plus : ∀ x y, Collapse.Iso (Collapse.product (B x) (B y)) (B (x+y)))
    (F : Factors) (L : FactorLaws F)
    (stage : ∀ G n, Collapse.Iso (factorOrder (Regroup.family F G) n) (B (stepLabel C G n))) :
    ¬ GraphEq PositiveExamples.triples PositiveExamples.pairs ∧
    BAEq (graphSum F L PositiveExamples.triples) (graphSum F L PositiveExamples.pairs) := by
  refine ⟨PositiveExamples.not_isomorphic, ⟨graphSum_iso_of_block_labels B plus L L _ _ _ _
    (stage PositiveExamples.triples) (stage PositiveExamples.pairs) 5 ?_⟩⟩
  intro b
  exact (six_steps C comm assoc 3 b (Or.inr rfl)).trans (six_steps C comm assoc 2 b (Or.inl rfl)).symm

end FaithfulBorel.LiteralCoding
