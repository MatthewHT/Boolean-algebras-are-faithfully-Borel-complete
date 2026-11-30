import RelativePieces
import StrictReflection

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
