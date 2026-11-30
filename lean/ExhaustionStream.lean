import Exhaustion
import StreamPresentation

namespace FaithfulBorel.Exhaustion.Decomposition
open StrictPrincipal Collapse Regroup OnePoint

/-- Transport the coordinate restrictions to the chosen presentations of
    the factors. This identifies the entire Boolean algebra with the
    eventually-zero/one sequences on the cofinal chain of differences. -/
noncomputable def presentation {A : BACode} (C : Decomposition A) (X : Family)
    (factor : ∀ n, Iso (principal A (C.coord n)) (factorOrder X n)) : Presentation A X := by
  let coord (x n : Nat) : (principal A (C.coord n)).carrier :=
    ⟨meet A x (C.coord n), (meet_le ..).2⟩
  let read (x : Nat) : Stream X := fun n => (factor n).toFun (coord x n)
  have tail (x) : Section (fun n => (read x n).val) := by
    obtain ⟨N,h | h⟩ := C.covers x
    · refine ⟨0,Or.inl rfl,N,fun n hn => ?_⟩
      have hi : coord x n = (principal A (C.coord n)).bot := Subtype.ext (C.zero_tail h hn)
      exact congrArg Subtype.val ((congrArg (factor n).toFun hi).trans (factor n).bot)
    · refine ⟨1,Or.inr rfl,N,fun n hn => ?_⟩
      have hi : coord x n = (principal A (C.coord n)).top := Subtype.ext (C.one_tail h hn)
      exact congrArg Subtype.val ((congrArg (factor n).toFun hi).trans (factor n).top)
  have compare (x y : Nat) : A.le x y ↔ ∀ n, X.le n (read x n).val (read y n).val :=
    (C.coordinate_order x y).trans (forall_congr' fun n => (factor n).le_iff (coord x n) (coord y n))
  refine ⟨read, tail, ?_, ?_, compare⟩
  · intro s hs
    let v (i : Nat) := ((factor i).invFun (s i)).val
    have hv (i) : A.le (v i) (C.coord i) := ((factor i).invFun (s i)).property
    have vtail : ∃ N, (∀ i, N≤i → v i = zero A) ∨ (∀ i, N≤i → v i = C.coord i) := by
      obtain ⟨e,he,N,hn⟩ := hs
      refine ⟨N, ?_⟩
      rcases he with rfl | rfl
      · left
        intro i hi
        have hb : s i = (factorOrder X i).bot := Subtype.ext (hn i hi)
        exact congrArg Subtype.val ((congrArg (factor i).invFun hb).trans (factor i).symm.bot)
      · right
        intro i hi
        have hb : s i = (factorOrder X i).top := Subtype.ext (hn i hi)
        exact congrArg Subtype.val ((congrArg (factor i).invFun hb).trans (factor i).symm.top)
    obtain ⟨x,hx⟩ := C.realize hv vtail
    refine ⟨x,funext fun n => ?_⟩
    have e : coord x n = (factor n).invFun (s n) := Subtype.ext (hx n)
    exact (congrArg (factor n).toFun e).trans ((factor n).right (s n))
  · intro x y h
    have xy := (compare x x).mp (A.boolean.refl _)
    have yx := (compare y y).mp (A.boolean.refl _)
    apply A.boolean.antisymm _ _ ((compare x y).mpr ?_) ((compare y x).mpr ?_)
    · simpa only [← h] using xy
    · simpa only [h] using yx

end FaithfulBorel.Exhaustion.Decomposition
