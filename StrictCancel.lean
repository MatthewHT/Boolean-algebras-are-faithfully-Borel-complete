import StrictDetection

namespace StrictPresentation.Detection

/-- Read the part of a valid word strictly to the left of an unoccupied
unit slot. All generators to its right contribute the identity. -/
private def leftAtom (cut : Nat) : Generator → Presented
  | .arrow f => if f.hi ≤ cut then label f else 0
  | .error _ _ => 0

private def leftValue (cut : Nat) : Word → Presented
  | [] => 0
  | g :: t => leftAtom cut g + leftValue cut t

private theorem leftValue_append (k : Nat) (l r : Word) :
    leftValue k (l ++ r) = leftValue k l + leftValue k r := by
  induction l with
  | nil => simp [leftValue, zero_add]
  | cons g t ih => simp [leftValue, ih, add_assoc]

private theorem localCut (cut : Nat) {l r : Word} (h : Rule l r)
    (P : Probe) (s : Nat → Mark) (vr : accept P s r) :
    countAt cut l = countAt cut r ∧
      (countAt cut l = 0 → leftValue cut l = leftValue cut r) := by
  cases h with
  | swap g h =>
    simp only [countAt, leftValue, add_zero, Nat.add_zero]
    exact ⟨Nat.add_comm _ _, fun _ => add_comm _ _⟩
  | @compose a b c F U H u v hu hv =>
    have cnt := split_bit a b c cut hu hv
    refine ⟨by simpa [countAt, weightAt, Arrow.ofEmb] using cnt, ?_⟩
    intro gap
    change bit a b cut + (bit b c cut + 0) = 0 at gap
    have outside : cut < a ∨ c ≤ cut := by
      have z : bit a c cut = 0 := by omega
      unfold bit at z
      split at z <;> omega
    have key := label_compose u v hu hv
    rcases outside with before | after
    · have hb : ¬ b ≤ cut := by omega
      have hc : ¬ c ≤ cut := by omega
      simp only [leftValue, leftAtom, Arrow.ofEmb, if_neg hb, if_neg hc, zero_add]
    · have hb : b ≤ cut := by omega
      simpa only [leftValue, leftAtom, Arrow.ofEmb, if_pos hb, if_pos after, add_zero] using key
  | mismatch _ _ _ _ _ => exact False.elim (vr _ (List.mem_cons_self _ _))
  | overlap _ _ _ _ => exact False.elim (vr _ (List.mem_cons_self _ _))
  | errorArrow _ _ _ => exact False.elim (vr _ (List.mem_cons_self _ _))
  | errorError _ _ _ _ => exact False.elim (vr _ (List.mem_cons_self _ _))

private theorem unchanged_left (cut : Nat) (P : Probe) {l r : Word} (h : Related l r)
    (valid : test P l) (empty : countAt cut l = 0) : leftValue cut l = leftValue cut r := by
  let prop := fun w => test P w ∧ countAt cut w = 0 ∧ leftValue cut w = leftValue cut l
  have inv (a b : Word) (hr : Rule a b) (pre post : Word) :
      prop (pre ++ a ++ post) ↔ prop (pre ++ b ++ post) := by
    have moved := test_invariant P (Related.append post (Related.prepend pre (.rule hr)))
    have for_valid (vb : test P (pre ++ b ++ post)) :
        countAt cut a = countAt cut b ∧ (countAt cut a = 0 → leftValue cut a = leftValue cut b) := by
      obtain ⟨_, s, _, fitsAll⟩ := vb
      apply localCut cut hr P s
      exact fun g hg => fitsAll g (List.mem_append_left _ (List.mem_append_right pre hg))
    constructor
    · rintro ⟨va, ga, ea⟩
      have vb := moved.mp va
      obtain ⟨cn, ev⟩ := for_valid vb
      simp only [count_append] at ga
      have zeroA : countAt cut a = 0 := by omega
      refine ⟨vb, by simpa only [count_append, ← cn] using ga, ?_⟩
      simpa only [leftValue_append, ← ev zeroA] using ea
    · rintro ⟨vb, gb, eb⟩
      obtain ⟨cn, ev⟩ := for_valid vb
      simp only [count_append] at gb
      have zeroA : countAt cut a = 0 := by omega
      refine ⟨moved.mpr vb, by simpa only [count_append, cn] using gb, ?_⟩
      simpa only [leftValue_append, ev zeroA] using eb
  exact ((invariant_of_rules prop inv h).mp ⟨valid, empty, rfl⟩).2.2.symm

private theorem separated_test (f t : Arrow) (gap : f.hi < t.lo) :
    ∃ P : Probe, test P [.arrow f, .arrow t] := by
  let P : Probe := ⟨f.lo, t.hi, fun _ _ => True⟩
  let mark (a : Nat) (G : Graph a) : Mark := ⟨⟨a,G⟩, fun _ => 0⟩
  let s n := if n = f.lo then mark f.lo f.source
    else if n = f.hi then mark f.hi f.target
    else if n = t.lo then mark t.lo t.source else mark t.hi t.target
  have hf := f.strict
  have ht := t.strict
  have sf : s f.lo = mark f.lo f.source := by simp [s]
  have sf' : s f.hi = mark f.hi f.target := by simp [s, show f.hi ≠ f.lo by omega]
  have st : s t.lo = mark t.lo t.source := by
    simp [s, show t.lo ≠ f.lo by omega, show t.lo ≠ f.hi by omega]
  have st' : s t.hi = mark t.hi t.target := by
    simp [s, show t.hi ≠ f.lo by omega, show t.hi ≠ f.hi by omega, show t.hi ≠ t.lo by omega]
  refine ⟨P, ?_, s, trivial, (accept_pair ..).mpr ?_⟩
  · intro i
    simp only [countAt,weightAt,Nat.add_zero,bit]
    split <;> split <;> omega
  · constructor
    · simp only [fits, sf, sf', mark, P]
      exact ⟨Nat.le_refl _, by omega, trivial, trivial, fun _ => trivial⟩
    · simp only [fits, st, st', mark, P]
      exact ⟨by omega, Nat.le_refl _, trivial, trivial, fun _ => trivial⟩

/-- An arrow whose support lies strictly to the right of a vacant slot
can be canceled from two labels lying to the left of that slot. -/
theorem cancel_far_tag (f g t : Arrow) (cut : Nat)
    (hf : f.hi ≤ cut) (hg : g.hi ≤ cut) (ht : cut < t.lo)
    (h : label f + label t = label g + label t) : label f = label g := by
  have related : Related [.arrow f, .arrow t] [.arrow g, .arrow t] := ofWord_eq_iff.mp h
  obtain ⟨P, valid⟩ := separated_test f t (by omega)
  have gap : countAt cut [.arrow f, .arrow t] = 0 := by
    simp [countAt, weightAt, bit, show ¬ cut < f.hi by omega, show ¬ t.lo ≤ cut by omega]
  have same := unchanged_left cut P related valid gap
  have ht' : ¬ t.hi ≤ cut := by have := t.strict; omega
  simpa only [leftValue, leftAtom, if_pos hf, if_pos hg, if_neg ht', add_zero] using same

end StrictPresentation.Detection
