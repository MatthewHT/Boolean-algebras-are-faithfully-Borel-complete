import StrictPrincipal

namespace FaithfulBorel.RelativePieces
open StrictPrincipal Collapse

/-- The piece r of p lying outside q, expressed using order alone. -/
def Piece (A : BACode) (q r p : Nat) :=
  IsJoin A.le q r p ∧ ∀ i, A.le i q → A.le i r → A.le i (zero A)

theorem Piece.lowers {A : BACode} {q r p} (h : Piece A q r p) :
    A.le q p ∧ A.le r p := (h.1 p).mp (A.boolean.refl p)

theorem Piece.disjoint {A : BACode} {q r p} (h : Piece A q r p) :
    meet A q r = zero A :=
  A.boolean.antisymm _ _ (h.2 _ (meet_le ..).1 (meet_le ..).2) (zero_le ..)

theorem Piece.comm {A : BACode} {q r p} (h : Piece A q r p) : Piece A r q p :=
  ⟨fun t => (h.1 t).trans and_comm, fun t hr hq => h.2 t hq hr⟩

theorem le_from_join {A : BACode} {q r s p} (h : IsJoin A.le q r p)
    (hs : A.le s p) (dis : meet A s q = zero A) : A.le s r := by
  have e : s = join A (meet A s q) (meet A s r) := by
    calc
      s = meet A s p := (meet_of_le A hs).symm
      _ = meet A s (join A q r) := congrArg _ (join_eq A h).symm
      _ = _ := dist A _ _ _
  exact e ▸ ((jo A _ _ _).mpr ⟨dis ▸ zero_le A r, (meet_le A s r).2⟩)

theorem Piece.unique {A : BACode} {q r s p}
    (h : Piece A q r p) (k : Piece A q s p) : r = s :=
  A.boolean.antisymm _ _ (le_from_join k.1 h.lowers.2 h.comm.disjoint)
    (le_from_join h.1 k.lowers.2 k.comm.disjoint)

noncomputable def difference (A : BACode) {q p} (h : A.le q p) : Nat :=
  Classical.choose (split_principal_with_complement A h)

theorem difference_spec (A : BACode) {q p} (h : A.le q p) :
    Piece A q (difference A h) p :=
  ⟨(Classical.choose_spec (split_principal_with_complement A h)).1,
    (Classical.choose_spec (split_principal_with_complement A h)).2.1⟩

noncomputable def Piece.iso {A : BACode} {q r p} (h : Piece A q r p) :
    Iso (principal A p) (product (principal A q) (principal A r)) := by
  apply Classical.choice
  obtain ⟨s,hj,hd,⟨e⟩⟩ := split_principal_with_complement A h.lowers.1
  have eq := h.unique (show Piece A q s p from ⟨hj,hd⟩)
  exact ⟨eq ▸ e⟩

theorem join_zero_zero (A : BACode) : join A (zero A) (zero A) = zero A :=
  join_of_le A (A.boolean.refl _)

/-- Consecutive differences d and e are disjoint. Their join is the
    difference over the whole two-step interval. -/
theorem Piece.combine {A : BACode} {x d y e z}
    (h : Piece A x d y) (k : Piece A y e z) :
    Piece A x (join A d e) z ∧ Piece A d e (join A d e) := by
  have de : Piece A d e (join A d e) :=
    ⟨jo A d e, fun i hd he => k.2 i (A.boolean.trans _ _ _ hd h.lowers.2) he⟩
  refine ⟨⟨?_,?_⟩,de⟩
  · intro t
    exact (k.1 t).trans (((and_congr (h.1 t) Iff.rfl).trans and_assoc).trans
      (and_congr Iff.rfl (jo A d e t).symm))
  · intro t hx ht
    have xe : meet A x e = zero A :=
      A.boolean.antisymm _ _ (k.2 _ (A.boolean.trans _ _ _ (meet_le A x e).1 h.lowers.1)
        (meet_le A x e).2) (zero_le ..)
    have ee : meet A x (join A d e) = zero A := by rw [dist, h.disjoint, xe, join_zero_zero]
    exact ee ▸ (mi A _ _ t).mpr ⟨hx,ht⟩

theorem apply_zero {A B : BACode} (e : BAIso A B) : e.f (zero A) = zero B := by
  apply B.boolean.antisymm _ _ _ (zero_le B _)
  simpa only [e.right_inv] using (e.order_iff _ _).mp (zero_le A (e.g (zero B)))

theorem Piece.map {A B : BACode} (e : BAIso A B) {q r p} (h : Piece A q r p) :
    Piece B (e.f q) (e.f r) (e.f p) := by
  constructor
  · intro t
    have k := ((e.order_iff p (e.g t)).symm.trans (h.1 _)).trans
      (and_congr (e.order_iff _ _) (e.order_iff _ _))
    simpa only [e.right_inv] using k
  · intro t hq hr
    have q' := (e.order_iff (e.g t) q).mpr (by simpa only [e.right_inv] using hq)
    have r' := (e.order_iff (e.g t) r).mpr (by simpa only [e.right_inv] using hr)
    simpa only [e.right_inv, apply_zero] using (e.order_iff _ _).mp (h.2 _ q' r')

end FaithfulBorel.RelativePieces
