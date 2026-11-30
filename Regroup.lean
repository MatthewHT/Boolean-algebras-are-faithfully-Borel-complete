import OnePoint

namespace FaithfulBorel.Regroup

open OnePoint

/-- A partition into nonempty finite consecutive intervals, in increasing
order. Monotonicity and surjectivity ensure that its block numbers go to infinity. -/
structure Partition where
  block : Nat → Nat
  mono : ∀ {i j}, i ≤ j → block i ≤ block j
  onto : ∀ b, ∃ i, block i = b

theorem Partition.bounded (P : Partition) (b : Nat) :
    ∃ N, ∀ i, P.block i = b → i < N := by
  obtain ⟨N, hN⟩ := P.onto (b+1)
  refine ⟨N, fun i hi => ?_⟩
  apply Nat.lt_of_not_ge
  intro h
  have := P.mono h
  omega

structure Family where
  carrier : Nat → Nat → Prop
  le : Nat → Nat → Nat → Prop
  zero : ∀ n, carrier n 0
  one : ∀ n, carrier n 1

def family (F : Factors) (G : Graph) : Family where
  carrier n := F.carrier n (graphPrefix G n)
  le n := F.le n (graphPrefix G n)
  zero _ := F.zero_mem _ _
  one _ := F.one_mem _ _

abbrev Coordinate (A : Family) (i : Nat) := {a : Nat // A.carrier i a}
abbrev Stream (A : Family) := (i : Nat) → Coordinate A i
abbrev Slot (P : Partition) (b : Nat) := {i : Nat // P.block i = b}
abbrev Block (A : Family) (P : Partition) (b : Nat) := (i : Slot P b) → Coordinate A i.val

def blockLe (A : Family) (P : Partition) (b : Nat) (s t : Block A P b) :=
  ∀ i, A.le i.val (s i).val (t i).val

def bitBlock (A : Family) (P : Partition) (b e : Nat) (he : e = 0 ∨ e = 1) :
    Block A P b := fun i => ⟨e, he.elim (fun h => h ▸ A.zero i.val) (fun h => h ▸ A.one i.val)⟩

structure BlockMap (A : Family) (P : Partition) (B : Family) (Q : Partition) where
  map : ∀ b, Block A P b → Block B Q b
  map_bit : ∀ b e he, map b (bitBlock A P b e he) = bitBlock B Q b e he

/-- Isomorphisms of corresponding finite block products. All four laws are
local to a single block. -/
structure BlockIso (A : Family) (P : Partition) (B : Family) (Q : Partition) where
  forward : BlockMap A P B Q
  backward : BlockMap B Q A P
  left : ∀ b s, backward.map b (forward.map b s) = s
  right : ∀ b t, forward.map b (backward.map b t) = t
  order_iff : ∀ b s t, blockLe A P b s t ↔ blockLe B Q b (forward.map b s) (forward.map b t)

private def restrictTo {A : Family} (P : Partition) (s : Stream A) (b : Nat) : Block A P b :=
  fun i => s i.val

private def assemble {A : Family} (P : Partition) (s : ∀ b, Block A P b) : Stream A :=
  fun i => s (P.block i) ⟨i,rfl⟩

private theorem restrict_assemble {A : Family} (P : Partition) (s : ∀ b, Block A P b) (b : Nat) :
    restrictTo P (assemble P s) b = s b := by
  funext i
  obtain ⟨i, rfl⟩ := i
  rfl

def applyBlocks {A B : Family} {P Q : Partition} (m : BlockMap A P B Q)
    (s : Stream A) : Stream B :=
  assemble Q (fun b => m.map b (restrictTo P s b))

private theorem restrict_apply {A B : Family} {P Q : Partition} (m : BlockMap A P B Q)
    (s : Stream A) (b : Nat) : restrictTo Q (applyBlocks m s) b = m.map b (restrictTo P s b) :=
  restrict_assemble _ _ _

theorem same_tail {A B : Family} {P Q : Partition} (m : BlockMap A P B Q)
    (s : Stream A) (hs : Section (fun i => (s i).val)) :
    Section (fun j => (applyBlocks m s j).val) := by
  obtain ⟨e, he, N, hN⟩ := hs
  obtain ⟨M, hM⟩ := Q.onto (P.block N + 1)
  refine ⟨e, he, M, ?_⟩
  intro j hj
  have hb : P.block N < Q.block j := Nat.lt_of_lt_of_le
    (hM ▸ Nat.lt_succ_self _) (Q.mono hj)
  have hconst : restrictTo P s (Q.block j) = bitBlock A P (Q.block j) e he := by
    funext i
    apply Subtype.ext
    apply hN
    apply Nat.le_of_not_lt
    intro hit
    have bad := P.mono (Nat.le_of_lt hit)
    rw [i.property] at bad
    omega
  have h := congrFun ((congrArg (m.map _) hconst).trans (m.map_bit _ e he)) ⟨j,rfl⟩
  exact congrArg Subtype.val h

theorem reverse_apply {A B : Family} {P Q : Partition} (m : BlockMap A P B Q)
    (r : BlockMap B Q A P) (hr : ∀ b t, r.map b (m.map b t) = t) (s : Stream A) :
    applyBlocks r (applyBlocks m s) = s := by
  funext i
  change r.map (P.block i) (restrictTo Q (applyBlocks m s) _) ⟨i,rfl⟩ = _
  rw [restrict_apply, hr]
  rfl

def streamLe (A : Family) (s t : Stream A) := ∀ i, A.le i (s i).val (t i).val

private theorem streamLe_iff {A : Family} (P : Partition) (s t : Stream A) :
    streamLe A s t ↔ ∀ b, blockLe A P b (restrictTo P s b) (restrictTo P t b) :=
  ⟨fun h _ i => h i.val, fun h i => h (P.block i) ⟨i,rfl⟩⟩

theorem apply_order {A B : Family} {P Q : Partition} (m : BlockIso A P B Q)
    (s t : Stream A) : streamLe A s t ↔ streamLe B (applyBlocks m.forward s) (applyBlocks m.forward t) := by
  rw [streamLe_iff P, streamLe_iff Q]
  apply forall_congr'
  intro b
  rw [restrict_apply, restrict_apply]
  exact m.order_iff b _ _

noncomputable def present (F : Factors) (G : Graph) (i : Nat) : Stream (family F G) :=
  fun n => ⟨canonicalCatalog.val (index canonicalCatalog F graphPrefix G i) n,
    enum_mem (valid_unbounded canonicalCatalog F graphPrefix) G i n⟩

theorem present_inj (F : Factors) (G : Graph) {i j : Nat} (h : present F G i = present F G j) :
    i = j := by
  apply enum_injective (valid_unbounded canonicalCatalog F graphPrefix) G
  apply canonicalCatalog.unique
  exact funext (fun n => congrArg Subtype.val (congrFun h n))

theorem present_onto (F : Factors) (G : Graph) (s : Stream (family F G))
    (hs : Section (fun n => (s n).val)) : ∃ i, present F G i = s := by
  obtain ⟨i, hi, _⟩ := section_has_unique_name canonicalCatalog F graphPrefix G _ hs (fun n => (s n).property)
  exact ⟨i, funext (fun n => Subtype.ext (congrFun hi n))⟩

theorem present_tail (F : Factors) (G : Graph) (i : Nat) :
    Section (fun n => (present F G i n).val) := canonicalCatalog.section_val _

private noncomputable def transfer {F T : Factors} {G H : Graph} {P Q : Partition}
    (m : BlockMap (family F G) P (family T H) Q) (i : Nat) : Nat :=
  Classical.choose (present_onto T H _ (same_tail m (present F G i) (present_tail F G i)))

private theorem transfer_spec {F T : Factors} {G H : Graph} {P Q : Partition}
    (m : BlockMap (family F G) P (family T H) Q) (i : Nat) :
    present T H (transfer m i) = applyBlocks m (present F G i) :=
  Classical.choose_spec (present_onto T H _ (same_tail m (present F G i) (present_tail F G i)))

/-- Regrouping along cofinal finite consecutive blocks preserves the
one-point sum. The inputs only compare the corresponding block products. -/
noncomputable def graphSum_iso {F T : Factors} (L : FactorLaws F) (K : FactorLaws T)
    {G H : Graph} {P Q : Partition} (m : BlockIso (family F G) P (family T H) Q) :
    BAIso (graphSum F L G) (graphSum T K H) where
  f := transfer m.forward
  g := transfer m.backward
  left_inv i := by
    apply present_inj F G
    rw [transfer_spec, transfer_spec, reverse_apply _ _ m.left]
  right_inv i := by
    apply present_inj T H
    rw [transfer_spec, transfer_spec, reverse_apply _ _ m.right]
  order_iff i j := by
    change streamLe (family F G) (present F G i) (present F G j) ↔
      streamLe (family T H) (present T H (transfer m.forward i)) (present T H (transfer m.forward j))
    rw [transfer_spec, transfer_spec]
    exact apply_order m _ _

/-- The alternating sequence of factors in Lemma 4.2. The two partitions of
the middle sequence may differ. All comparisons remain finite products. -/
structure CommonRefinement (A B : Family) where
  middle : Family
  leftBlocks : Partition
  middleLeft : Partition
  rightBlocks : Partition
  middleRight : Partition
  left : BlockIso A leftBlocks middle middleLeft
  right : BlockIso B rightBlocks middle middleRight

private noncomputable def through {F T : Factors} {G H : Graph} {A : Family}
    {P Q R U : Partition} (l : BlockMap (family F G) P A Q) (r : BlockMap A R (family T H) U)
    (i : Nat) : Nat :=
  Classical.choose (present_onto T H _ (same_tail r _ (same_tail l _ (present_tail F G i))))

private theorem through_spec {F T : Factors} {G H : Graph} {A : Family}
    {P Q R U : Partition} (l : BlockMap (family F G) P A Q) (r : BlockMap A R (family T H) U)
    (i : Nat) : present T H (through l r i) = applyBlocks r (applyBlocks l (present F G i)) :=
  Classical.choose_spec (present_onto T H _ (same_tail r _ (same_tail l _ (present_tail F G i))))

/-- Pass through a shared refinement. For the argument in the paper the
middle coordinates consist of the alternating forward/backward factors. -/
noncomputable def CommonRefinement.iso {F T : Factors} (L : FactorLaws F) (K : FactorLaws T)
    {G H : Graph} (w : CommonRefinement (family F G) (family T H)) :
    BAIso (graphSum F L G) (graphSum T K H) where
  f := through w.left.forward w.right.backward
  g := through w.right.forward w.left.backward
  left_inv i := by
    apply present_inj F G
    rw [through_spec, through_spec, reverse_apply _ _ w.right.right, reverse_apply _ _ w.left.left]
  right_inv i := by
    apply present_inj T H
    rw [through_spec, through_spec, reverse_apply _ _ w.left.right, reverse_apply _ _ w.right.left]
  order_iff i j := by
    change streamLe (family F G) (present F G i) (present F G j) ↔
      streamLe (family T H) (present T H _) (present T H _)
    rw [through_spec, through_spec, apply_order w.right, reverse_apply _ _ w.right.right,
      reverse_apply _ _ w.right.right]
    exact apply_order w.left _ _

end FaithfulBorel.Regroup
