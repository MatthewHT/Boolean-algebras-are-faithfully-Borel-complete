import StrictDetection

namespace StrictPresentation.Detection

private theorem located (t : Nat) (w : Word) (h : 0 < countAt t w) :
    ∃ g ∈ w, 0 < weightAt t g := by
  induction w with
  | nil => simp [countAt] at h
  | cons g w ih =>
    by_cases hg : 0 < weightAt t g
    · exact ⟨g, List.mem_cons_self .., hg⟩
    · obtain ⟨v,hv,hn⟩ := ih (by simp [countAt] at h; omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, hn⟩

private theorem sameGraph {n} {F G : Graph n}
    (h : (⟨n,F⟩ : (m : Nat) × Graph m) = ⟨n,G⟩) : F = G := by cases h; rfl

private theorem two_bits (a b c t : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    bit a b t + bit b c t = bit a c t := by
  unfold bit
  split <;> split <;> split <;> omega

/-- Read a word tiling [a,b) from the left. At each occupied slot there is
    precisely one possible next interval. Its endpoint graph is the source
    for the remaining tiling. This proves existence of the composite as an
    actual labeled embedding even when the word was originally unordered. -/
theorem compress_tiling (world : Nat → (n : Nat) × Graph n) {a b : Nat}
    (F : Graph a) (T : Graph b) (hf : world a = ⟨a,F⟩) (ht : world b = ⟨b,T⟩)
    (hab : a < b) (w : Word) (tile : Tiling world a b w) :
    ∃ f : Emb F T, ofWord w = label (.ofEmb f hab) := by
  have count := tile.coverage a
  obtain ⟨g,hg,hpos⟩ := located a w (by rw [count]; simp [bit,hab])
  obtain ⟨pre,post,hword⟩ := List.append_of_mem hg
  have hvalid := tile.valid g hg
  cases g with
  | error _ _ => exact hvalid.elim
  | arrow first =>
    obtain ⟨lo,mid,G,U,u,hu⟩ := first
    change a ≤ lo ∧ mid ≤ b ∧ world lo = ⟨lo,G⟩ ∧ world mid = ⟨mid,U⟩ at hvalid
    change 0 < bit lo mid a at hpos
    have eqLo : lo = a := by
      unfold bit at hpos
      split at hpos <;> omega
    subst lo
    have eqG := sameGraph (hf.symm.trans hvalid.2.2.1)
    subst G
    let remn := pre ++ post
    have formula (t : Nat) : bit a mid t + countAt t remn = bit a b t := by
      have e := tile.coverage t
      rw [hword] at e
      simpa only [remn, count_append, countAt, weightAt, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using e
    have restCoverage (t : Nat) : countAt t remn = bit mid b t := by
      have h := formula t
      have u' := two_bits a mid b t (Nat.le_of_lt hu) hvalid.2.1
      omega
    have rest : Tiling world mid b remn := by
      refine ⟨restCoverage, ?_⟩
      intro v hv
      have old : v ∈ w := by
        rw [hword]
        rcases List.mem_append.mp hv with hp | hp
        · exact List.mem_append_left _ hp
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
      have h := tile.valid v old
      cases v with
      | error _ _ => exact h
      | arrow e =>
        have hle := weight_le hv e.lo
        have he := e.strict
        rw [restCoverage] at hle
        change bit e.lo e.hi e.lo ≤ bit mid b e.lo at hle
        have next : mid ≤ e.lo := by
          by_cases good : mid ≤ e.lo
          · exact good
          · simp [bit,he,good] at hle
        exact ⟨next,h.2⟩
    have whole : ofWord w = label (.ofEmb u hu) + ofWord remn := by
      rw [hword]
      change ofWord pre + (label (.ofEmb u hu) + ofWord post) =
        label (.ofEmb u hu) + (ofWord pre + ofWord post)
      rw [← add_assoc, add_comm (ofWord pre), add_assoc]
    have hstop := hvalid.2.1
    rcases Nat.eq_or_lt_of_le hstop with e | more
    · subst mid
      have eT := sameGraph (hvalid.2.2.2.symm.trans ht)
      subst U
      have empty : remn = [] := by
        cases e : remn with
        | nil => rfl
        | cons g l =>
          have z := rest.valid g (by rw [e]; exact List.mem_cons_self ..)
          cases g with
          | error _ _ => exact z.elim
          | arrow v =>
            have h₁ := z.1
            have h₂ := z.2.1
            have h₃ := v.strict
            omega
      exact ⟨u, (by simpa only [empty, show ofWord [] = 0 from rfl, add_zero] using whole)⟩
    · obtain ⟨v,hv⟩ := compress_tiling world U T hvalid.2.2.2 ht more remn rest
      exact ⟨u.thenEmb v, whole.trans ((congrArg _ hv).trans (label_compose u v hu more))⟩
termination_by w.length
decreasing_by simp [hword, remn]

end StrictPresentation.Detection
