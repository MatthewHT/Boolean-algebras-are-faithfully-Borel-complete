import StrictForward
import StrictCoherence

namespace FaithfulBorel.RealizationTable
open OnePoint StrictForward Collapse StrictCoherence

/-- Input from the rigid Ketonen theorem, with a fixed countable presentation
    of each positive arrow factor. The constants 0 and 1 name its endpoints. -/
structure RigidRealization extends RigidFamily where
  arrow : StrictPresentation.Arrow → NormalFactor
  ops : ∀ f, FactorOps (arrow f).carrier (arrow f).le
  identifies : ∀ f, Iso (arrow f).order (algebra (StrictPresentation.label f))

private theorem agree_bits (G H : Graph) (qs : List (Nat × Nat)) :
    edgeBits G qs = edgeBits H qs → ∀ z ∈ qs, G.adj z.1 z.2 ↔ H.adj z.1 z.2 := by
  classical
  induction qs with
  | nil => simp
  | cons ab qs ih =>
    obtain ⟨a,b⟩ := ab
    intro h
    simp only [edgeBits] at h
    have head : G.adj a b ↔ H.adj a b := by
      by_cases hg : G.adj a b <;> by_cases hh : H.adj a b <;> simp_all <;> omega
    have tail : edgeBits G qs = edgeBits H qs := by
      by_cases hg : G.adj a b <;> simp_all <;> omega
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact head
    · exact ih tail z hz

private theorem equal_restriction {G H : Graph} {n : Nat} (h : graphPrefix G n = graphPrefix H n)
    (m : Nat) (hm : m ≤ n+1) : restriction G m = restriction H m := by
  cases m with
  | zero => rfl
  | succ m =>
    have edge : (fun i j : Fin (m+1) => G.adj i.val j.val) = (fun i j : Fin (m+1) => H.adj i.val j.val) := by
      funext i j
      apply propext
      apply agree_bits G H (prefixQuestions (n+1)) h (i.val,j.val)
      apply List.mem_flatMap.mpr
      refine ⟨i.val, List.mem_range.mpr (Nat.lt_of_lt_of_le i.isLt hm), ?_⟩
      exact List.mem_map.mpr ⟨j.val, List.mem_range.mpr (Nat.lt_of_lt_of_le j.isLt hm), rfl⟩
    have ext (U V : StrictPresentation.Graph (m+1)) (e : U.edge = V.edge) : U=V := by
      cases U; cases V; cases e; rfl
    exact ext _ _ edge

private theorem arrow_ext {a b} {F F' : StrictPresentation.Graph a} {H H' : StrictPresentation.Graph b}
    {f : StrictPresentation.Emb F H} {g : StrictPresentation.Emb F' H'} {h : a<b}
    (eF : F=F') (eH : H=H') (eq : ∀ i, f.map i = g.map i) :
    StrictPresentation.Arrow.ofEmb f h = .ofEmb g h := by
  subst F'; subst H'
  have he : f = g := by cases f; cases g; congr; exact funext eq
  rw [he]

private theorem same_step {G H : Graph} {n : Nat} (h : graphPrefix G n = graphPrefix H n) :
    stepArrow G n = stepArrow H n :=
  arrow_ext (equal_restriction h n (by omega)) (equal_restriction h (n+1) (by omega)) (fun _ => rfl)

private def empty : Graph := ⟨fun _ _ => False, fun h => h, fun _ h => h⟩

/-- Read the finite labeled inclusion from the adjacency-table code. For
    unused codes a default supplies an entry. It is never selected by a graph. -/
noncomputable def readStep (n c : Nat) : StrictPresentation.Arrow := by
  classical
  exact if h : ∃ G, graphPrefix G n = c then stepArrow (Classical.choose h) n else stepArrow empty n

theorem readStep_spec (G : Graph) (n : Nat) : readStep n (graphPrefix G n) = stepArrow G n := by
  have ex : ∃ H, graphPrefix H n = graphPrefix G n := ⟨G,rfl⟩
  simp only [readStep, dif_pos ex]
  exact same_step (Classical.choose_spec ex)

noncomputable def table (R : RigidRealization) : Factors where
  carrier n c := (R.arrow (readStep n c)).carrier
  le n c := (R.arrow (readStep n c)).le
  zero_mem n c := (R.arrow (readStep n c)).zero
  one_mem n c := (R.arrow (readStep n c)).one

noncomputable def laws (R : RigidRealization) : FactorLaws (table R) :=
  fun n c => R.ops (readStep n c)

noncomputable def data (R : RigidRealization) : FactorData presentedLabels (table R) where
  algebra := R.algebra
  plus := R.plus
  arrow := R.arrow
  identified := R.identifies
  stage G n := by
    change Iso (R.arrow (readStep n (graphPrefix G n))).order (R.algebra (StrictPresentation.label (stepArrow G n)))
    rw [readStep_spec]
    exact R.identifies _

end FaithfulBorel.RealizationTable
