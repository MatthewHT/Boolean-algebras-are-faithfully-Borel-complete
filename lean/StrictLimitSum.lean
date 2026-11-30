import StrictLimit

namespace FaithfulBorel.StrictLimit

open StrictPresentation StrictForward OnePoint Regroup Collapse

private theorem restriction_edge (G : FaithfulBorel.Graph) {n : Nat} (i j : Fin n) :
    (restriction G n).edge i j ↔ G.adj i.val j.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ _ => exact Iff.rfl

private noncomputable def toNames (C : Chain) (j : Nat) :
    Emb (C.stage j) (restriction C.limit (C.n j)) where
  map := C.name j
  injective x y h := by simpa only [C.at_name] using congrArg (C.atName j) h
  induced x y := (C.limit_at j x y).trans (restriction_edge _ _ _).symm

private noncomputable def fromNames (C : Chain) (j : Nat) :
    Emb (restriction C.limit (C.n j)) (C.stage j) where
  map := C.atName j
  injective x y h := by simpa only [C.name_at] using congrArg (C.name j) h
  induced x y := (restriction_edge _ _ _).trans
    (by simpa only [C.name_at] using (C.limit_at j (C.atName j x) (C.atName j y)).symm)

/-- The finite relabelings by themselves never receive a monoid label.
Both crossing maps contain a strictly increasing stage transition. -/
private noncomputable def rise (C : Chain) (j : Nat) :=
  (C.step j).thenEmb (toNames C (j+1))

private noncomputable def fall (C : Chain) (j : Nat) :=
  (fromNames C j).thenEmb (C.step j)

private theorem emb_ext {a b : Nat} {U : StrictPresentation.Graph a} {V : StrictPresentation.Graph b}
    {f g : Emb U V} (h : ∀ i, f.map i = g.map i) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private theorem rise_fall (C : Chain) (j : Nat) :
    (rise C j).thenEmb (fall C (j+1)) = (C.step j).thenEmb (C.step (j+1)) := by
  apply emb_ext
  intro i
  exact congrArg (C.step (j+1)).map (C.at_name _ _)

private theorem fall_rise (C : Chain) (j : Nat) :
    (fall C j).thenEmb (rise C (j+1)) =
      inclusion C.limit (Nat.le_of_lt (Nat.lt_trans (C.strict j) (C.strict (j+1)))) := by
  apply emb_ext
  intro i
  apply Fin.ext
  exact (C.name_step _ _).trans ((C.name_step _ _).trans (congrArg Fin.val (C.name_at j i)))

private noncomputable def mixed (C : Chain) (j : Nat) : Arrow :=
  if j % 2 = 0 then .ofEmb (rise C j) (C.strict j) else .ofEmb (fall C j) (C.strict j)

private def pairCuts : Cuts := ⟨fun k => 2*k,rfl,fun _ => by dsimp; omega⟩

private def shiftCuts : Cuts where
  atN
    | 0 => 0
    | k+1 => 2*k+1
  zero := rfl
  strict := by intro k; cases k <;> dsimp <;> omega

private def namedCuts (C : Chain) : Cuts where
  atN k := C.n (shiftCuts.atN k)
  zero := rfl
  strict k := Nat.lt_of_lt_of_le (C.strict _) (C.n_mono (shiftCuts.strict k))

private theorem chainBlocks {M : Type} [Add M] (T : Labels M) (C : Chain) (k : Nat) :
    blockLabel (fun j => T.tag (C.stepArrow j)) (pairCuts.atN k) (pairCuts.predLength k) =
    blockLabel (fun j => T.tag (mixed C j)) (pairCuts.atN k) (pairCuts.predLength k) := by
  have len : pairCuts.predLength k = 1 := by unfold Cuts.predLength pairCuts; dsimp; omega
  rw [len]
  change T.tag (C.stepArrow (2*k)) + T.tag (C.stepArrow (2*k+1)) =
    T.tag (mixed C (2*k)) + T.tag (mixed C (2*k+1))
  rw [mixed, if_pos (show 2*k%2=0 by omega), mixed, if_neg (show ¬ (2*k+1)%2=0 by omega)]
  unfold Chain.stepArrow
  rw [T.compose, T.compose, rise_fall]

private theorem namedBlocks {M : Type} [Add M] (T : Labels M) (C : Chain) (k : Nat) :
    blockLabel (fun j => T.tag (StrictForward.stepArrow C.limit j))
      ((namedCuts C).atN k) ((namedCuts C).predLength k) =
    blockLabel (fun j => T.tag (mixed C j)) (shiftCuts.atN k) (shiftCuts.predLength k) := by
  rw [block_span]
  simp only [Cuts.stop]
  cases k with
  | zero =>
    change T.tag (.ofEmb (inclusion C.limit (Nat.zero_le (C.n 1))) _) = T.tag (mixed C 0)
    rw [mixed, if_pos (by decide : 0%2=0)]
    have eq : rise C 0 = inclusion C.limit (Nat.zero_le (C.n 1)) := emb_ext (fun i => Fin.elim0 i)
    rw [eq]
  | succ k =>
    have len : shiftCuts.predLength (k+1) = 1 := by unfold Cuts.predLength shiftCuts; dsimp; omega
    rw [len]
    change T.tag (.ofEmb (inclusion C.limit (a := _) (b := _) _) _) =
      T.tag (mixed C (2*k+1)) + T.tag (mixed C (2*k+1+1))
    rw [mixed, if_neg (show ¬ (2*k+1)%2=0 by omega), mixed, if_pos (show (2*k+1+1)%2=0 by omega)]
    rw [T.compose, fall_rise]

private def factorsOf (p : Nat → NormalFactor) : Family where
  carrier j := (p j).carrier
  le j := (p j).le
  zero j := (p j).zero
  one j := (p j).one

/-- Compare the chain sum with the sum for the standard exhaustion of
its graph on ℕ. The intermediate factors alternate between the original
and relabeled stages; every label is a strictly increasing embedding. -/
noncomputable def chainRefinement {M : Type} [Add M] {T : Labels M} {F : Factors}
    (D : FactorData T F) (C : Chain) (A : Family)
    (factor : ∀ j, Iso (factorOrder A j) (D.algebra (T.tag (C.stepArrow j)))) :
    CommonRefinement A (family F C.limit) := by
  let middle := factorsOf (fun j => D.arrow (mixed C j))
  let arrows := fun j => T.tag (mixed C j)
  have hm (j : Nat) : Iso (factorOrder middle j) (D.algebra (arrows j)) := D.identified _
  exact {
    middle := middle
    leftBlocks := pairCuts.partition, middleLeft := pairCuts.partition
    rightBlocks := (namedCuts C).partition, middleRight := shiftCuts.partition
    left := matchBlocks D.algebra D.plus A middle _ arrows _ _ factor hm (chainBlocks T C)
    right := matchBlocks D.algebra D.plus _ middle _ arrows _ _ (D.stage C.limit) hm (namedBlocks T C) }

noncomputable def chainSumIso {M : Type} [Add M] {T : Labels M} {F S : Factors}
    (D : FactorData T F) (LF : FactorLaws F) (LS : FactorLaws S)
    (C : Chain) (G : FaithfulBorel.Graph)
    (factor : ∀ j, Iso (factorOrder (family S G) j) (D.algebra (T.tag (C.stepArrow j)))) :
    BAIso (graphSum S LS G) (graphSum F LF C.limit) :=
  CommonRefinement.iso LS LF (chainRefinement D C (family S G) factor)

end FaithfulBorel.StrictLimit
