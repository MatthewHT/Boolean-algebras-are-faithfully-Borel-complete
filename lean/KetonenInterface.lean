import RealizationTable
import StrictPrincipal
import StrictCountability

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
