import StrictTiling

namespace StrictPresentation.Detection

/-- Subtracting a strict initial embedding from a strictly longer one
    recovers an actual finite induced embedding, including its composite. -/
theorem recover_remainder {a b c : Nat} {F : Graph a} {U : Graph b} {H : Graph c}
    (u : Emb F U) (v : Emb F H) (hu : a < b) (hv : b < c) (z : Presented)
    (h : label (.ofEmb u hu) + z = label (.ofEmb v (Nat.lt_trans hu hv))) :
    ∃ r : Emb U H, z = label (.ofEmb r hv) ∧ u.thenEmb r = v := by
  revert h
  refine Quotient.inductionOn z (fun w h => ?_)
  obtain ⟨world,hb,hc,tile⟩ := remainder_tiling u v hu hv w h.symm
  obtain ⟨r,hr⟩ := compress_tiling world U H hb hc hv w tile
  refine ⟨r,hr,?_⟩
  have eq : label (.ofEmb (u.thenEmb r) (Nat.lt_trans hu hv)) =
      label (.ofEmb v (Nat.lt_trans hu hv)) :=
    (label_compose u r hu hv).symm.trans ((congrArg (fun y => label (.ofEmb u hu) + y) hr.symm).trans h)
  have he := label_injective _ _ eq
  change Arrow.mk a c F H (u.thenEmb r) _ = Arrow.mk a c F H v _ at he
  cases he
  rfl

end StrictPresentation.Detection
