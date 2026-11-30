import Presentations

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
