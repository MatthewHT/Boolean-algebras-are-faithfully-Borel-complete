import StrictForward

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
