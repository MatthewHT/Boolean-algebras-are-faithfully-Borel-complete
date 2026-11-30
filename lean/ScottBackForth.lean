import StrictPrincipal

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
