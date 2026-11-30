import Std

/-! The strict finite-embedding presentation. Graphs here are labeled, so
successful composition requires equality of the middle graph. This models
composition up to isomorphism after consistently choosing representatives. -/
namespace StrictPresentation

structure Graph (n : Nat) where
  edge : Fin n → Fin n → Prop
  symm : ∀ i j, edge i j → edge j i
  loopless : ∀ i, ¬ edge i i

structure Emb {m n : Nat} (G : Graph m) (H : Graph n) where
  map : Fin m → Fin n
  injective : ∀ i j, map i = map j → i = j
  induced : ∀ i j, G.edge i j ↔ H.edge (map i) (map j)

def Emb.thenEmb {a b c : Nat} {F : Graph a} {G : Graph b} {H : Graph c}
    (u : Emb F G) (v : Emb G H) : Emb F H where
  map i := v.map (u.map i)
  injective := fun i j h => u.injective i j (v.injective _ _ h)
  induced := fun i j => (u.induced i j).trans (v.induced _ _)

structure Arrow where
  lo : Nat
  hi : Nat
  source : Graph lo
  target : Graph hi
  map : Emb source target
  strict : lo < hi

def Arrow.ofEmb {a b : Nat} {F : Graph a} {H : Graph b} (u : Emb F H) (h : a < b) :
    Arrow := ⟨a, b, F, H, u, h⟩

def Arrow.length (f : Arrow) : Nat := f.hi - f.lo

theorem Arrow.length_pos (f : Arrow) : 0 < f.length :=
  Nat.sub_pos_of_lt f.strict

inductive Generator where
  | arrow (f : Arrow)
  | error (n : Nat) (positive : 0 < n)

def Generator.weight : Generator → Nat
  | .arrow f => f.length
  | .error n _ => n

theorem Generator.weight_pos (g : Generator) : 0 < g.weight := by
  cases g with
  | arrow f => exact f.length_pos
  | error n h => exact h

abbrev Word := List Generator

/-- Disjoint intervals with a genuine gap have no relation merging them. -/
inductive Rule : Word → Word → Prop where
  | swap (g h : Generator) : Rule [g, h] [h, g]
  | compose {a b c : Nat} {F : Graph a} {U : Graph b} {H : Graph c}
      (u : Emb F U) (v : Emb U H) (hu : a < b) (hv : b < c) :
      Rule [.arrow (.ofEmb u hu), .arrow (.ofEmb v hv)]
        [.arrow (.ofEmb (u.thenEmb v) (Nat.lt_trans hu hv))]
  | mismatch {a b c : Nat} {F : Graph a} {U V : Graph b} {H : Graph c}
      (u : Emb F U) (v : Emb V H) (hu : a < b) (hv : b < c) (hne : U ≠ V) :
      Rule [.arrow (.ofEmb u hu), .arrow (.ofEmb v hv)] [.error (c-a) (by omega)]
  | overlap (f g : Arrow) (hl : f.lo < g.hi) (hr : g.lo < f.hi) :
      Rule [.arrow f, .arrow g]
        [.error (f.length + g.length) (Nat.add_pos_left f.length_pos _)]
  | errorArrow (n : Nat) (hn : 0 < n) (f : Arrow) :
      Rule [.error n hn, .arrow f] [.error (n + f.length) (Nat.add_pos_left hn _)]
  | errorError (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
      Rule [.error m hm, .error n hn] [.error (m+n) (Nat.add_pos_left hm _)]

/-- The least equivalence relation that contains the defining equations
and is closed under appending the same word on either side. -/
inductive Related : Word → Word → Prop where
  | refl (l : Word) : Related l l
  | symm {l r} : Related l r → Related r l
  | trans {l m r} : Related l m → Related m r → Related l r
  | rule {l r} : Rule l r → Related l r
  | prepend (w : Word) {l r} : Related l r → Related (w ++ l) (w ++ r)
  | append (w : Word) {l r} : Related l r → Related (l ++ w) (r ++ w)

theorem invariant_of_rules (p : Word → Prop)
    (h : ∀ l r, Rule l r → ∀ pre post : Word, p (pre ++ l ++ post) ↔ p (pre ++ r ++ post))
    {l r : Word} (e : Related l r) : p l ↔ p r := by
  have context : ∀ pre post : Word, p (pre ++ l ++ post) ↔ p (pre ++ r ++ post) := by
    induction e with
    | refl _ => exact fun _ _ => Iff.rfl
    | symm _ ih => exact fun _ _ => (ih _ _).symm
    | trans _ _ ih₁ ih₂ => exact fun _ _ => (ih₁ _ _).trans (ih₂ _ _)
    | rule hr => exact h _ _ hr
    | prepend w _ ih =>
      intro pre post
      simpa only [List.append_assoc] using ih (pre ++ w) post
    | append w _ ih =>
      intro pre post
      simpa only [List.append_assoc] using ih pre (w ++ post)
  simpa using context [] []

def wordSetoid : Setoid Word where
  r := Related
  iseqv := ⟨Related.refl, Related.symm, Related.trans⟩

abbrev Presented := Quotient wordSetoid
def ofWord (w : Word) : Presented := Quotient.mk _ w

theorem ofWord_eq_iff {l r : Word} : ofWord l = ofWord r ↔ Related l r :=
  ⟨Quotient.exact, Quotient.sound (s := wordSetoid)⟩

instance : Zero Presented := ⟨ofWord []⟩
instance : Add Presented where
  add x y := Quotient.liftOn₂ x y (fun l r => ofWord (l ++ r))
    (fun _ r s _ hl hr => ofWord_eq_iff.mpr ((Related.append r hl).trans (Related.prepend s hr)))

def label (f : Arrow) : Presented := ofWord [.arrow f]
def error (n : Nat) (hn : 0 < n) : Presented := ofWord [.error n hn]

theorem ofWord_append (l r : Word) : ofWord (l ++ r) = ofWord l + ofWord r := rfl

theorem add_assoc (x y z : Presented) : (x + y) + z = x + (y + z) := by
  refine Quotient.inductionOn₃ x y z (fun l r s => ?_)
  exact congrArg ofWord (List.append_assoc l r s)

theorem zero_add (x : Presented) : 0 + x = x := by
  exact Quotient.inductionOn x (fun _ => rfl)

theorem add_zero (x : Presented) : x + 0 = x := by
  exact Quotient.inductionOn x (fun l => congrArg ofWord (List.append_nil l))

private theorem moveLast (g : Generator) (l : Word) : Related (g :: l) (l ++ [g]) := by
  induction l with
  | nil => exact .refl _
  | cons h t ih =>
    exact (Related.append t (.rule (.swap g h))).trans (.prepend [h] ih)

theorem add_comm (x y : Presented) : x + y = y + x := by
  refine Quotient.inductionOn₂ x y (fun l r => ofWord_eq_iff.mpr ?_)
  induction l with
  | nil => rw [List.nil_append, List.append_nil]; exact .refl _
  | cons g t ih =>
    exact (Related.prepend [g] ih).trans
      (by simpa [List.append_assoc] using Related.append t (moveLast g r))

theorem label_compose {a b c : Nat} {F : Graph a} {U : Graph b} {H : Graph c}
    (u : Emb F U) (v : Emb U H) (hu : a < b) (hv : b < c) :
    label (.ofEmb u hu) + label (.ofEmb v hv) =
    label (.ofEmb (u.thenEmb v) (Nat.lt_trans hu hv)) :=
  ofWord_eq_iff.mpr (.rule (.compose u v hu hv))

theorem label_mismatch {a b c : Nat} {F : Graph a} {U V : Graph b} {H : Graph c}
    (u : Emb F U) (v : Emb V H) (hu : a < b) (hv : b < c) (hne : U ≠ V) :
    label (.ofEmb u hu) + label (.ofEmb v hv) = error (c-a) (by omega) :=
  ofWord_eq_iff.mpr (.rule (.mismatch u v hu hv hne))

theorem label_overlap (f g : Arrow) (hl : f.lo < g.hi) (hr : g.lo < f.hi) :
    label f + label g = error (f.length + g.length) (Nat.add_pos_left f.length_pos _) :=
  ofWord_eq_iff.mpr (.rule (.overlap f g hl hr))

theorem error_add_label (n : Nat) (hn : 0 < n) (f : Arrow) :
    error n hn + label f = error (n + f.length) (Nat.add_pos_left hn _) :=
  ofWord_eq_iff.mpr (.rule (.errorArrow n hn f))

theorem error_add_error (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    error m hm + error n hn = error (m+n) (Nat.add_pos_left hm _) :=
  ofWord_eq_iff.mpr (.rule (.errorError m n hm hn))

def wordDegree : Word → Nat
  | [] => 0
  | g :: t => g.weight + wordDegree t

theorem wordDegree_append (l r : Word) : wordDegree (l ++ r) = wordDegree l + wordDegree r := by
  induction l with
  | nil => simp [wordDegree]
  | cons g t ih => simp [wordDegree, ih, Nat.add_assoc]

theorem wordDegree_rule {l r : Word} (e : Rule l r) : wordDegree l = wordDegree r := by
  cases e <;> simp [wordDegree, Generator.weight, Arrow.length, Arrow.ofEmb] <;> omega

theorem wordDegree_related {l r : Word} (e : Related l r) : wordDegree l = wordDegree r := by
  induction e with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rule h => exact wordDegree_rule h
  | prepend _ _ ih => simp only [wordDegree_append, ih]
  | append _ _ ih => simp only [wordDegree_append, ih]

def degree : Presented → Nat := Quotient.lift wordDegree (fun _ _ => wordDegree_related)

theorem degree_add (x y : Presented) : degree (x + y) = degree x + degree y :=
  Quotient.inductionOn₂ x y wordDegree_append

theorem degree_zero : degree 0 = 0 := rfl
theorem degree_label (f : Arrow) : degree (label f) = f.length := Nat.add_zero _
theorem degree_error (n : Nat) (hn : 0 < n) : degree (error n hn) = n := Nat.add_zero _

theorem eq_zero_iff_degree_zero (x : Presented) : x = 0 ↔ degree x = 0 := by
  constructor
  · rintro rfl
    rfl
  · refine Quotient.inductionOn x (fun w => ?_)
    cases w with
    | nil => exact fun _ => rfl
    | cons g t =>
      intro h
      change g.weight + wordDegree t = 0 at h
      have hp := g.weight_pos
      omega

theorem label_ne_zero (f : Arrow) : label f ≠ 0 := by
  intro h
  have z := (eq_zero_iff_degree_zero _).mp h
  rw [degree_label] at z
  exact (Nat.ne_of_gt f.length_pos) z

theorem conical (x y : Presented) (h : x + y = 0) : x = 0 ∧ y = 0 := by
  have d := (eq_zero_iff_degree_zero _).mp h
  rw [degree_add] at d
  exact ⟨(eq_zero_iff_degree_zero _).mpr (by omega), (eq_zero_iff_degree_zero _).mpr (by omega)⟩

end StrictPresentation
