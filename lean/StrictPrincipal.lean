import StrictForward
import PrefixBound
import StrictDetection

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
