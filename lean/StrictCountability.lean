import StrictPresentation

namespace StrictPresentation

/-! Explicit numerical codes for finite graphs, embeddings and finite words.
The quotient map sends the countable family of words onto the monoid. -/

private def pair : Nat → Nat → Nat
  | 0, b => 2 * b + 1
  | a + 1, b => 2 * pair a b + 2

private theorem pair_pos (a b : Nat) : 0 < pair a b := by cases a <;> simp [pair] <;> omega

private theorem pair_inj {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d := by
  induction a generalizing c with
  | zero => cases c <;> simp [pair] at h <;> omega
  | succ a ih =>
    cases c with
    | zero => simp [pair] at h; omega
    | succ c =>
      have hh : pair a b = pair c d := by simp [pair] at h; omega
      obtain ⟨rfl, rfl⟩ := ih hh
      exact ⟨rfl, rfl⟩

def tupleCode : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _+1, f => pair (f 0) (tupleCode (fun i => f i.succ))

theorem tupleCode_inj {n : Nat} {f g : Fin n → Nat} (h : tupleCode f = tupleCode g) :
    f = g := by
  induction n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨hz, hs⟩ := pair_inj h
    have tail : (fun i : Fin n => f i.succ) = (fun i => g i.succ) := ih hs
    exact funext (Fin.cases hz (fun i => congrFun tail i))

noncomputable def graphCode {n : Nat} (G : Graph n) : Nat := by
  classical
  exact tupleCode (fun i => tupleCode (fun j => if G.edge i j then 1 else 0))

theorem graphCode_inj {n : Nat} {G H : Graph n} (h : graphCode G = graphCode H) : G = H := by
  classical
  have hEdge : G.edge = H.edge := by
    funext i j
    apply propext
    have hh := congrFun (tupleCode_inj (congrFun (tupleCode_inj h) i)) j
    by_cases a : G.edge i j <;> by_cases b : H.edge i j <;> simp_all
  cases G
  cases H
  cases hEdge
  rfl

private def mapCode {m n : Nat} {G : Graph m} {H : Graph n} (u : Emb G H) : Nat :=
  tupleCode (fun i => (u.map i).val)

private theorem mapCode_inj {m n : Nat} {G : Graph m} {H : Graph n} {u v : Emb G H}
    (h : mapCode u = mapCode v) : u = v := by
  have he : u.map = v.map := funext (fun i => Fin.ext (congrFun (tupleCode_inj h) i))
  cases u
  cases v
  cases he
  rfl

noncomputable def arrowCode (f : Arrow) : Nat :=
  pair f.lo (pair f.hi (pair (graphCode f.source) (pair (graphCode f.target) (mapCode f.map))))

theorem arrowCode_inj {f g : Arrow} (h : arrowCode f = arrowCode g) : f = g := by
  obtain ⟨a,b,F,H,u,hu⟩ := f
  obtain ⟨c,d,K,L,v,hv⟩ := g
  obtain ⟨rfl,h⟩ := pair_inj h
  obtain ⟨rfl,h⟩ := pair_inj h
  obtain ⟨hs,h⟩ := pair_inj h
  obtain ⟨ht,hm⟩ := pair_inj h
  cases graphCode_inj hs
  cases graphCode_inj ht
  cases mapCode_inj hm
  rfl

private noncomputable def generatorCode : Generator → Nat
  | .arrow f => 2 * arrowCode f
  | .error n _ => 2 * n + 1

private theorem generatorCode_inj {u v : Generator} (h : generatorCode u = generatorCode v) :
    u = v := by
  cases u <;> cases v <;> simp [generatorCode] at h ⊢
  · apply arrowCode_inj
    omega
  all_goals omega

private noncomputable def wordCode : Word → Nat
  | [] => 0
  | g :: t => pair (generatorCode g) (wordCode t)

private theorem wordCode_inj {l r : Word} (h : wordCode l = wordCode r) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons g t => exact False.elim ((Nat.ne_of_gt (pair_pos _ _)) h.symm)
  | cons g t ih =>
    cases r with
    | nil => exact False.elim ((Nat.ne_of_gt (pair_pos _ _)) h)
    | cons f s =>
      obtain ⟨hg, ht⟩ := pair_inj h
      cases generatorCode_inj hg
      cases ih ht
      rfl

/-- A surjection from the natural numbers, allowing repetitions of
different words representing the same presented element. -/
noncomputable def enumerate (n : Nat) : Presented := by
  classical
  exact if h : ∃ w, wordCode w = n then ofWord (Classical.choose h) else 0

theorem enumerate_surjective (x : Presented) : ∃ n, enumerate n = x := by
  classical
  refine Quotient.inductionOn x (fun w => ?_)
  have h : ∃ v, wordCode v = wordCode w := ⟨w, rfl⟩
  exact ⟨wordCode w, by
    unfold enumerate
    rw [dif_pos h, wordCode_inj (Classical.choose_spec h)]
    rfl⟩

end StrictPresentation
