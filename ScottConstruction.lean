import ExactImage
import ScottBackForth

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
