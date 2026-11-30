import OnePoint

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
