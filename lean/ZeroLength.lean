import Std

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
