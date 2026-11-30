import StrictPresentation

namespace StrictPresentation.Detection

def bit (lo hi t : Nat) : Nat := if lo ≤ t ∧ t < hi then 1 else 0

def weightAt (t : Nat) : Generator → Nat
  | .arrow f => bit f.lo f.hi t
  | .error _ _ => 0

def countAt (t : Nat) : Word → Nat
  | [] => 0
  | g :: w => weightAt t g + countAt t w

theorem count_append (t : Nat) (u v : Word) :
    countAt t (u++v) = countAt t u + countAt t v := by
  induction u with
  | nil => simp [countAt]
  | cons g w ih => simp [countAt, ih, Nat.add_assoc]

theorem weight_le {g : Generator} {w : Word} (hg : g ∈ w) (t : Nat) :
    weightAt t g ≤ countAt t w := by
  induction w with
  | nil => simp at hg
  | cons a w ih =>
    rcases List.mem_cons.mp hg with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem split_bit (a b c t : Nat) (hu : a < b) (hv : b < c) :
    bit a b t + bit b c t = bit a c t := by
  unfold bit
  split <;> split <;> split <;> omega

/-- The graph and a coloring of its vertices at a boundary. -/
structure Mark where
  object : (n : Nat) × Graph n
  color : Nat → Nat

structure Probe where
  lo : Nat
  hi : Nat
  observe : Mark → Mark → Prop

def fits (P : Probe) (s : Nat → Mark) : Generator → Prop
  | .error _ _ => False
  | .arrow f =>
    P.lo ≤ f.lo ∧ f.hi ≤ P.hi ∧
    (s f.lo).object = ⟨f.lo, f.source⟩ ∧ (s f.hi).object = ⟨f.hi, f.target⟩ ∧
    ∀ i : Fin f.lo, (s f.lo).color i.val = (s f.hi).color (f.map.map i).val

def accept (P : Probe) (s : Nat → Mark) (w : Word) := ∀ g ∈ w, fits P s g

theorem accept_append (P : Probe) (s : Nat → Mark) (u v : Word) :
    accept P s (u++v) ↔ accept P s u ∧ accept P s v := by
  constructor
  · exact fun h => ⟨fun g hg => h g (List.mem_append_left _ hg),
      fun g hg => h g (List.mem_append_right _ hg)⟩
  · rintro ⟨hu,hv⟩ g hg
    exact (List.mem_append.mp hg).elim (hu g) (hv g)

theorem accept_pair (P : Probe) (s : Nat → Mark) (g h : Generator) :
    accept P s [g,h] ↔ fits P s g ∧ fits P s h := by simp [accept]

theorem accept_one (P : Probe) (s : Nat → Mark) (g : Generator) :
    accept P s [g] ↔ fits P s g := by simp [accept]

def test (P : Probe) (w : Word) :=
  (∀ t, countAt t w ≤ 1) ∧ ∃ s, P.observe (s P.lo) (s P.hi) ∧ accept P s w

private def contextTest (P : Probe) (ctx w : Word) :=
  (∀ t, countAt t ctx + countAt t w ≤ 1) ∧
    ∃ s, P.observe (s P.lo) (s P.hi) ∧ accept P s ctx ∧ accept P s w

private theorem contextual (P : Probe) (pre w post : Word) :
    test P (pre++w++post) ↔ contextTest P (pre++post) w := by
  simp only [test, contextTest, count_append, accept_append]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, and_assoc, and_left_comm, and_comm]

private theorem no_error (P : Probe) (ctx : Word) (n : Nat) (h : 0<n) :
    ¬ contextTest P ctx [.error n h] := by
  rintro ⟨_, s, _, _, hh⟩
  exact (accept_one ..).mp hh

private theorem split_possible {a b c : Nat} {F : Graph a} {U : Graph b} {H : Graph c}
    (P : Probe) (ctx : Word) (u : Emb F U) (v : Emb U H) (hu : a < b) (hv : b < c)
    (s : Nat → Mark) (hc : ∀ t, countAt t ctx + bit a c t ≤ 1)
    (ho : P.observe (s P.lo) (s P.hi)) (hctx : accept P s ctx)
    (h : fits P s (.arrow (.ofEmb (u.thenEmb v) (Nat.lt_trans hu hv)))) :
    ∃ s', P.observe (s' P.lo) (s' P.hi) ∧ accept P s' ctx ∧
      fits P s' (.arrow (.ofEmb u hu)) ∧ fits P s' (.arrow (.ofEmb v hv)) := by
  rcases h with ⟨hl,hr,hf,hh,hmap⟩
  change P.lo ≤ a at hl
  change c ≤ P.hi at hr
  let mark : Mark := ⟨⟨b,U⟩, fun j => if hj : j < b then (s c).color (v.map ⟨j,hj⟩).val else 0⟩
  let s' := fun n => if n = b then mark else s n
  have off {i : Nat} (h : i ≠ b) : s' i = s i := if_neg h
  have onB : s' b = mark := if_pos rfl
  refine ⟨s', ?_, ?_, ?_, ?_⟩
  · rw [off (i := P.lo) (by omega), off (i := P.hi) (by omega)]
    exact ho
  · intro g hg
    have old := hctx g hg
    cases g with
    | error n h => exact old
    | arrow f =>
      have disjoint (t) (hx : f.lo ≤ t ∧ t < f.hi) (hy : a ≤ t ∧ t < c) : False := by
        have cnt := hc t
        have pos := weight_le hg t
        simp [weightAt, bit, hx, hy] at cnt pos
        omega
      have fin := f.strict
      have h1 : f.lo ≠ b := by
        intro e
        exact disjoint b (by omega) (by omega)
      have h2 : f.hi ≠ b := by
        intro e
        exact disjoint (b-1) (by omega) (by omega)
      simpa only [fits, off h1, off h2] using old
  · change P.lo ≤ a ∧ b ≤ P.hi ∧ (s' a).object = _ ∧ (s' b).object = _ ∧ _
    rw [off (i := a) (by omega), onB]
    refine ⟨hl, by omega, hf, rfl, ?_⟩
    intro i
    change (s' a).color i.val = (s' b).color (u.map i).val
    rw [off (i := a) (by omega), onB]
    simpa only [mark, dif_pos (u.map i).isLt] using hmap i
  · change P.lo ≤ b ∧ c ≤ P.hi ∧ (s' b).object = _ ∧ (s' c).object = _ ∧ _
    rw [onB, off (i := c) (by omega)]
    refine ⟨by omega, hr, rfl, hh, ?_⟩
    intro i
    change (s' b).color i.val = (s' c).color (v.map i).val
    rw [onB, off (i := c) (by omega)]
    have hi : i.val < b := i.isLt
    simp [mark, hi]

private theorem context_rule (P : Probe) (ctx : Word) {l r : Word} (h : Rule l r) :
    contextTest P ctx l ↔ contextTest P ctx r := by
  cases h with
  | swap g h =>
    simp only [contextTest, countAt, Nat.add_zero, accept_pair, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc, and_comm, and_left_comm, and_assoc]
  | @compose a b c F U H u v hu hv =>
    simp only [contextTest, countAt, weightAt, Arrow.ofEmb, Nat.add_zero,
      split_bit a b c _ hu hv, accept_one, accept_pair]
    constructor
    · rintro ⟨hc,s,ho,hctx,hl,hr⟩
      refine ⟨hc,s,ho,hctx,hl.1,hr.2.1,hl.2.2.1,hr.2.2.2.1,?_⟩
      exact fun i => (hl.2.2.2.2 i).trans (hr.2.2.2.2 (u.map i))
    · rintro ⟨hc,s,ho,hctx,huv⟩
      exact ⟨hc,split_possible P ctx u v hu hv s hc ho hctx huv⟩
  | @mismatch a b c F U V H u v hu hv hne =>
    apply iff_of_false _ (no_error P ctx _ _)
    rintro ⟨_,s,_,_,h⟩
    obtain ⟨p,q⟩ := (accept_pair ..).mp h
    have he : (Sigma.mk b U : (n : Nat) × Graph n) = ⟨b,V⟩ := p.2.2.2.1.symm.trans q.2.2.1
    apply hne
    cases he
    rfl
  | overlap f g hl hr =>
    apply iff_of_false _ (no_error P ctx _ _)
    rintro ⟨hc,_⟩
    let t := max f.lo g.lo
    have hf : f.lo ≤ t ∧ t < f.hi := by dsimp [t]; have := f.strict; omega
    have hg : g.lo ≤ t ∧ t < g.hi := by dsimp [t]; have := g.strict; omega
    have h := hc t
    simp [countAt,weightAt,bit,hf,hg] at h
  | errorArrow n hn f =>
    apply iff_of_false _ (no_error P ctx _ _)
    rintro ⟨_,s,_,_,h⟩
    exact ((accept_pair ..).mp h).1
  | errorError m n hm hn =>
    apply iff_of_false _ (no_error P ctx _ _)
    rintro ⟨_,s,_,_,h⟩
    exact ((accept_pair ..).mp h).1

theorem test_invariant (P : Probe) {l r : Word} (h : Related l r) : test P l ↔ test P r :=
  invariant_of_rules _ (fun l r hr pre post =>
    (contextual P pre l post).trans ((context_rule P _ hr).trans (contextual P pre r post).symm)) h

def probe (f : Arrow) : Probe where
  lo := f.lo
  hi := f.hi
  observe l r := l.object = ⟨f.lo,f.source⟩ ∧ r.object = ⟨f.hi,f.target⟩ ∧
    (∀ i : Fin f.lo, l.color i.val = (f.map.map i).val) ∧ (∀ j, r.color j = j)

private theorem accepts_self (f : Arrow) : test (probe f) [.arrow f] := by
  let left : Mark := ⟨⟨f.lo,f.source⟩, fun i =>
    if h : i < f.lo then (f.map.map ⟨i,h⟩).val else 0⟩
  let right : Mark := ⟨⟨f.hi,f.target⟩,id⟩
  let s := fun n => if n = f.lo then left else right
  have hl : s f.lo = left := if_pos rfl
  have hr : s f.hi = right := if_neg (Nat.ne_of_gt f.strict)
  have hc (i : Fin f.lo) : left.color i.val = (f.map.map i).val := by
    simp [left, i.isLt]
  refine ⟨?_, s, ?_, ?_⟩
  · intro t
    simp only [countAt, Nat.add_zero, weightAt, bit]
    split <;> decide
  · change (s f.lo).object = _ ∧ (s f.hi).object = _ ∧ _ ∧ _
    simpa only [probe, hl, hr] using
      (show left.object = ⟨f.lo,f.source⟩ ∧ right.object = ⟨f.hi,f.target⟩ ∧
        (∀ i : Fin f.lo, left.color i.val = (f.map.map i).val) ∧ (∀ j, right.color j = j)
        from ⟨rfl,rfl,hc,fun _ => rfl⟩)
  · apply (accept_one ..).mpr
    exact ⟨Nat.le_refl _,Nat.le_refl _,congrArg Mark.object hl,congrArg Mark.object hr,
      fun i => by rw [hl,hr]; exact hc i⟩

/-- A tiling specifies the common labeled graph at each occupied boundary
    and covers exactly the slots in [a,b), each once. -/
structure Tiling (world : Nat → (n : Nat) × Graph n) (a b : Nat) (w : Word) : Prop where
  coverage : ∀ t, countAt t w = bit a b t
  valid : ∀ g ∈ w, match g with
    | .error _ _ => False
    | .arrow f => a ≤ f.lo ∧ f.hi ≤ b ∧ world f.lo = ⟨f.lo,f.source⟩ ∧
        world f.hi = ⟨f.hi,f.target⟩

private theorem rule_count (P : Probe) (ctx : Word) {l r : Word} (e : Rule l r)
    (ok : contextTest P ctx l) (t : Nat) : countAt t l = countAt t r := by
  have ok' := (context_rule P ctx e).mp ok
  cases e with
  | swap g h => simp [countAt, Nat.add_comm]
  | compose u v hu hv =>
    simpa only [countAt, weightAt, Arrow.ofEmb, Nat.add_zero] using split_bit _ _ _ t hu hv
  | mismatch => exact (no_error P ctx _ _ ok').elim
  | overlap => exact (no_error P ctx _ _ ok').elim
  | errorArrow => exact (no_error P ctx _ _ ok').elim
  | errorError => exact (no_error P ctx _ _ ok').elim

/-- Successful tests preserve exact slot counts in every equivalent word. -/
theorem count_of_related (P : Probe) {l r : Word} (he : Related l r)
    (h : test P l) (t : Nat) : countAt t l = countAt t r := by
  let fixed := countAt t l
  have inv (v w : Word) (rel : Rule v w) (pre post : Word) :
      (test P (pre++v++post) ∧ countAt t (pre++v++post) = fixed) ↔
      (test P (pre++w++post) ∧ countAt t (pre++w++post) = fixed) := by
    have ht := (contextual P pre v post).trans
      ((context_rule P _ rel).trans (contextual P pre w post).symm)
    constructor
    · rintro ⟨hs,hc⟩
      have eq := rule_count P _ rel ((contextual P pre v post).mp hs) t
      exact ⟨ht.mp hs, by simpa only [count_append,eq] using hc⟩
    · rintro ⟨hs,hc⟩
      have ok := ht.mpr hs
      have eq := rule_count P _ rel ((contextual P pre v post).mp ok) t
      exact ⟨ok, by simpa only [count_append,eq] using hc⟩
  have res := (invariant_of_rules (fun w => test P w ∧ countAt t w = fixed) inv he).mp ⟨h,rfl⟩
  exact res.2.symm

/-- Removing an initial arrow from a longer single arrow leaves a genuine
    tiling of the difference interval, with the forced endpoint graph types. -/
theorem remainder_tiling {a b c : Nat} {F : Graph a} {U : Graph b} {H : Graph c}
    (u : Emb F U) (v : Emb F H) (hu : a < b) (hv : b < c) (w : Word)
    (eq : label (.ofEmb v (Nat.lt_trans hu hv)) = label (.ofEmb u hu) + ofWord w) :
    ∃ world : Nat → (n : Nat) × Graph n, world b = ⟨b,U⟩ ∧ world c = ⟨c,H⟩ ∧
      Tiling world b c w := by
  let f := Arrow.ofEmb v (Nat.lt_trans hu hv)
  let g := Arrow.ofEmb u hu
  have rel : Related [.arrow f] (.arrow g :: w) := ofWord_eq_iff.mp eq
  have ok := accepts_self f
  obtain ⟨_,s,obs,accepts⟩ := (test_invariant _ rel).mp ok
  have first := accepts _ (List.mem_cons_self _ _)
  refine ⟨fun i => (s i).object, first.2.2.2.1, obs.2.1, ?_⟩
  have coverage (t : Nat) : countAt t w = bit b c t := by
    have he := count_of_related _ rel ok t
    change bit a c t + 0 = bit a b t + countAt t w at he
    have sp := split_bit a b c t hu hv
    omega
  refine ⟨coverage, ?_⟩
  intro q hq
  have good := accepts q (List.mem_cons_of_mem _ hq)
  cases q with
  | error n hn => exact good
  | arrow j =>
    have inc := weight_le hq j.lo
    rw [coverage] at inc
    have hlt := j.strict
    have hlow : b ≤ j.lo := by
      by_cases h : b ≤ j.lo
      · exact h
      · simp [weightAt,bit,Nat.le_refl,hlt,h] at inc
    exact ⟨hlow,good.2.1,good.2.2.1,good.2.2.2.1⟩

/-- A non-error generator dividing a single arrow must be supported inside
    that arrow. This rules out every far-out summand of a finite prefix. -/
theorem divisor_bounds {f g : Arrow} (z : Presented) :
    label f = label g + z → f.lo ≤ g.lo ∧ g.hi ≤ f.hi := by
  refine Quotient.inductionOn z (fun w h => ?_)
  have eq : Related [.arrow f] (.arrow g :: w) := ofWord_eq_iff.mp h
  obtain ⟨_,s,_,hw⟩ := (test_invariant _ eq).mp (accepts_self f)
  have hg := hw (.arrow g) (List.mem_cons_self _ _)
  exact ⟨hg.1,hg.2.1⟩

/-- No error divides a single arrow in the strict presentation. -/
theorem error_not_divisor (f : Arrow) (n : Nat) (hn : 0 < n) (z : Presented) :
    label f ≠ error n hn + z := by
  refine Quotient.inductionOn z (fun w h => ?_)
  have eq : Related [.arrow f] (.error n hn :: w) := ofWord_eq_iff.mp h
  obtain ⟨_,s,_,hw⟩ := (test_invariant _ eq).mp (accepts_self f)
  exact hw (.error n hn) (List.mem_cons_self _ _)

/-- Equal single-arrow labels have identical endpoints, labeled graphs,
    and vertex maps. This concerns the repaired positive-length presentation. -/
theorem label_injective (f g : Arrow) (he : label f = label g) : f = g := by
  have h₁ := divisor_bounds 0 (he.trans (add_zero _).symm)
  have h₂ := divisor_bounds 0 (he.symm.trans (add_zero _).symm)
  obtain ⟨a,b,F,H,u,hu⟩ := f
  obtain ⟨a',b',F',H',v,hv⟩ := g
  change a ≤ a' ∧ b' ≤ b at h₁
  change a' ≤ a ∧ b ≤ b' at h₂
  have ha : a = a' := by omega
  have hb : b = b' := by omega
  subst a'
  subst b'
  let f := Arrow.ofEmb u hu
  let g := Arrow.ofEmb v hv
  have eq : Related [.arrow f] [.arrow g] := ofWord_eq_iff.mp he
  obtain ⟨_,s,observed,ok⟩ := (test_invariant _ eq).mp (accepts_self f)
  have hvfit := (accept_one ..).mp ok
  have leq : (Sigma.mk a F : (n : Nat) × Graph n) = ⟨a,F'⟩ :=
    observed.1.symm.trans hvfit.2.2.1
  have req : (Sigma.mk b H : (n : Nat) × Graph n) = ⟨b,H'⟩ :=
    observed.2.1.symm.trans hvfit.2.2.2.1
  have hF : F = F' := by cases leq; rfl
  have hH : H = H' := by cases req; rfl
  subst F'
  subst H'
  have hm (i : Fin a) : u.map i = v.map i := Fin.ext
    ((observed.2.2.1 i).symm.trans ((hvfit.2.2.2.2 i).trans (observed.2.2.2 _)))
  have huv : u = v := by
    cases u
    cases v
    cases funext hm
    rfl
  cases huv
  rfl

end StrictPresentation.Detection
