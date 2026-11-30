import Presentations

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
