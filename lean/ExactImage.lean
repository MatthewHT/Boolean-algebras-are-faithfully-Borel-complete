import ExactRange
import StrictLadder

namespace FaithfulBorel.ExactImage

open OnePoint Collapse StrictForward StrictPrincipal
open ExactRange (Stage Sentences)
open StrictPresentation (Arrow Emb label)

/-- Characterization by the chosen Scott sentences of the concrete
    countable algebras realizing the strict-arrow labels. -/
def ScottSpec {F : Factors} (D : FactorData presentedLabels F) (S : Sentences) : Prop :=
  ∀ (a : Arrow) (x : Nat) (A : BACode), ExactRange.block S a x A ↔
    Nonempty (Iso (principal A x) (D.algebra (label a)))

theorem piece_iff {A : BACode} {x d z} :
    ExactRange.difference A x d z ↔ RelativePieces.Piece A x d z :=
  ⟨fun h => ⟨h.1,fun t ht hd => h.2 t ht hd (zero A)⟩,
    fun h => ⟨h.1,fun t ht hd j => A.boolean.trans _ _ _ (h.2 t ht hd) (zero_le A j)⟩⟩

private theorem empty_ext {b} {H : StrictPresentation.Graph b}
    (p q : Emb ExactRange.emptyGraph H) : p = q := by
  have he : p.map = q.map := funext (fun i => Fin.elim0 i)
  cases p; cases q; cases he; rfl

private theorem prefix_sum (F : Stage) (u : Arrow) (hs : ExactRange.startsAt F u) :
    label F.prefixArrow + label u = label (ExactRange.targetStage u).prefixArrow := by
  obtain ⟨a,P,hp⟩ := F
  obtain ⟨b,c,U,V,v,hv⟩ := u
  change Sigma.mk a P = Sigma.mk b U at hs
  cases hs
  let initial : Stage := ⟨a,P,hp⟩
  let last : Stage := ⟨c,V,by omega⟩
  change label (Arrow.ofEmb initial.prefixArrow.map hp) + label (.ofEmb v hv) =
    label (Arrow.ofEmb last.prefixArrow.map last.pos)
  rw [StrictPresentation.label_compose, empty_ext (initial.prefixArrow.map.thenEmb v) last.prefixArrow.map]

theorem localAdditivity {F : Factors} (D : FactorData presentedLabels F) {S : Sentences}
    (sc : ScottSpec D S) (A : BACode) : ExactRange.LocalAdditivity S A := by
  intro st u x d z hs hx hp hd
  obtain ⟨left⟩ := (sc _ _ _).mp hx
  obtain ⟨right⟩ := (sc _ _ _).mp hd
  apply (sc _ _ _).mpr
  have full := ((piece_iff.mp hp).iso.trans (left.prod right)).trans (D.plus _ _)
  exact ⟨(prefix_sum st u hs) ▸ full⟩

def bounded (F : Factors) (L : FactorLaws F) (G : Graph) (x : Nat) : Prop :=
  ∃ n, (graphSum F L G).le x (intervalTop F G 0 n)

private def prefixStage (G : Graph) (n : Nat) (hn : 0 < n) : Stage := ⟨n,restriction G n,hn⟩

private theorem prefixLabel (G : Graph) {n : Nat} (hn : 0 < n) :
    span presentedLabels G 0 n hn = label (prefixStage G n hn).prefixArrow := by
  have h := empty_ext (inclusion G (Nat.zero_le n)) (prefixStage G n hn).prefixArrow.map
  exact congrArg (fun v => label (Arrow.ofEmb v hn)) h

private noncomputable def prefIso {F : Factors} (D : FactorData presentedLabels F) (L : FactorLaws F)
    (G : Graph) (n : Nat) (hn : 0 < n) :
    Iso (principal (graphSum F L G) (intervalTop F G 0 n)) (D.algebra (label (prefixStage G n hn).prefixArrow)) :=
  prefixLabel G hn ▸ intervalIso D L G 0 n hn

/-- A positive-length prefix type cannot contain arbitrary far-out stages:
    factor rigidity would make their arrow labels divide this one prefix. -/
theorem typed_bounded {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) {S : Sentences} (sc : ScottSpec D S) (rigid : FactorRigidity D)
    (G : Graph) {x : Nat} {st : Stage} (type : ExactRange.block S st.prefixArrow x (graphSum F L G)) :
    bounded F L G x := by
  let A := graphSum F L G
  rcases boundedPrefix_or_containsTail F L G x with bound | ⟨N,tail⟩
  · exact bound
  · let j := max N st.size
    let stage := intervalTop F G j (j+1)
    have below : A.le stage x := tail j (Nat.le_max_left _ _)
    obtain ⟨r,⟨split⟩⟩ := split_principal A below
    obtain ⟨source⟩ := (sc _ _ _).mp type
    let step := intervalIso D L G j (j+1) (Nat.lt_succ_self j)
    obtain ⟨z,hz⟩ := rigid st.prefixArrow (.ofEmb (inclusion G (Nat.le_succ j)) (Nat.lt_succ_self j))
      A r ((source.symm.trans split).trans (step.prod (ident _)))
    have bounds := StrictPresentation.Detection.divisor_bounds
      (f := st.prefixArrow) (g := .ofEmb (inclusion G (Nat.le_succ j)) (Nat.lt_succ_self j)) z hz
    have bad : j+1 ≤ st.size := bounds.2
    have le : st.size ≤ j := Nat.le_max_right _ _
    omega

theorem ideal_iff_bounded {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) {S : Sentences} (sc : ScottSpec D S) (rigid : FactorRigidity D)
    (G : Graph) (x : Nat) : ExactRange.ideal S x (graphSum F L G) ↔ bounded F L G x := by
  let A := graphSum F L G
  constructor
  · rintro ⟨p,hp,st,ht⟩
    obtain ⟨n,hn⟩ := typed_bounded D L sc rigid G ht
    exact ⟨n,A.boolean.trans _ _ _ hp hn⟩
  · rintro ⟨n,hn⟩
    let r := n+1
    have hr : 0 < r := Nat.zero_lt_succ n
    exact ⟨intervalTop F G 0 r,A.boolean.trans _ _ _ hn (StrictLadder.prefix_mono F L G (Nat.le_succ n)),
      prefixStage G r hr, (sc _ _ _).mpr ⟨prefIso D L G r hr⟩⟩

/-- Elements of finite support form a proper maximal ideal. If p has an
    eventually-one tail, adjoining the complementary finite prefix covers
    every coordinate and therefore generates the whole algebra. -/
theorem bounded_maximal (F : Factors) (L : FactorLaws F) (G : Graph) :
    RangeClass.maximalIdeal (fun a b (_ : Unit) => (graphSum F L G).le a b)
      (fun a _ => bounded F L G a) () := by
  let A := graphSum F L G
  let q := fun n => intervalTop F G 0 n
  let v := fun p => canonicalCatalog.val (index canonicalCatalog F graphPrefix G p)
  have mem (p i) := enum_mem (valid_unbounded canonicalCatalog F graphPrefix) G p i
  have self (n) : bounded F L G (q n) := ⟨n,A.boolean.refl _⟩
  refine ⟨⟨q 0,self 0⟩,?_,?_,?_,?_⟩
  · rintro a b ⟨n,hn⟩ hab
    exact ⟨n,A.boolean.trans _ _ _ hab hn⟩
  · rintro a b ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨q (max n m),self _,A.boolean.trans _ _ _ hn (StrictLadder.prefix_mono F L G (Nat.le_max_left _ _)),
      A.boolean.trans _ _ _ hm (StrictLadder.prefix_mono F L G (Nat.le_max_right _ _))⟩
  · have sec : Section (fun _ => 1) := ⟨1,Or.inr rfl,0,fun _ _ => rfl⟩
    obtain ⟨one,read,_⟩ := section_has_unique_name canonicalCatalog F graphPrefix G _
      sec (fun i => F.one_mem i (graphPrefix G i))
    refine ⟨one,?_⟩
    rintro ⟨n,hn⟩
    have h10 := hn n
    change F.le n (graphPrefix G n) (v one n) (v (q n) n) at h10
    have a1 : v one n = 1 := congrFun read n
    have a0 : v (q n) n = 0 := by simpa [intervalBit,q,v] using intervalTop_at F G 0 n n
    rw [a1,a0] at h10
    have eq := (L n (graphPrefix G n)).antisymm (F.one_mem _ _) (F.zero_mem _ _) h10
      ((L _ _).lower (F.one_mem _ _))
    exact (by decide : (1 : Nat) ≠ 0) eq
  · intro p outside
    rcases boundedPrefix_or_containsTail F L G p with finite | ⟨n,tail⟩
    · exact (outside finite).elim
    · refine ⟨q n,self n,?_⟩
      intro t hpt hqt u i
      have upper : F.le i (graphPrefix G i) 1 (v t i) := by
        by_cases h : i < n
        · have h1 : v (q n) i = 1 := by simpa [v,q,intervalBit,h] using intervalTop_at F G 0 n i
          exact h1 ▸ hqt i
        · have h1 : v (intervalTop F G i (i+1)) i = 1 := by
            simpa [v,intervalBit] using intervalTop_at F G i (i+1) i
          exact h1 ▸ (A.boolean.trans _ _ _ (tail i (Nat.le_of_not_lt h)) hpt) i
      exact (L i (graphPrefix G i)).trans (mem u i) (F.one_mem _ _) (mem t i)
        ((L _ _).upper (mem u i)) upper

/-- Each actual graph sum satisfies the exact Scott-sentence range criterion.
    The complement becomes an exact arrow factor after adding one more stage. -/
theorem candidate_of_graphSum {F : Factors} (D : FactorData presentedLabels F)
    (L : FactorLaws F) (real : StrictLadder.Realization D) {S : Sentences} (sc : ScottSpec D S)
    (G : Graph) : ExactRange.candidate S (graphSum F L G) := by
  let A := graphSum F L G
  let q := fun n => intervalTop F G 0 n
  have idealBound (x) := ideal_iff_bounded D L sc real.divisor G x
  constructor
  · simpa only [RangeClass.maximalIdeal,idealBound] using bounded_maximal F L G
  · intro x y st hx hy
    obtain ⟨i,hi⟩ := typed_bounded D L sc real.divisor G hx
    obtain ⟨j,hj⟩ := (idealBound _).mp hy
    let n := max st.size (max i j) + 1
    have hsn : st.size < n := by dsimp [n]; omega
    have hn : 0 < n := by dsimp [n]; omega
    have xin : A.le x (q n) := A.boolean.trans _ _ _ hi
      (StrictLadder.prefix_mono F L G (by dsimp [n]; omega))
    have yin : A.le y (q n) := A.boolean.trans _ _ _ hj
      (StrictLadder.prefix_mono F L G (by dsimp [n]; omega))
    let d := RelativePieces.difference A xin
    have df := RelativePieces.difference_spec A xin
    let s := intervalTop F G n (n+1)
    have step := StrictLadder.prefix_piece F L G (Nat.le_succ n)
    have both := RelativePieces.Piece.combine df step
    let z := q (n+1)
    let r := join A d s
    have boundz : ExactRange.ideal S z A := (idealBound _).mpr ⟨n+1,A.boolean.refl _⟩
    have nxt : A.le (q n) z := step.lowers.1
    refine ⟨z,r,boundz,A.boolean.trans _ _ _ xin nxt,A.boolean.trans _ _ _ yin nxt,
      piece_iff.mpr both.1,?_⟩
    obtain ⟨old⟩ := (sc _ _ _).mp hx
    let T := prefixStage G n hn
    let first := prefIso D L G n hn
    let corner := (first.symm.trans df.iso).trans (old.prod (ident (principal A d)))
    obtain ⟨v,⟨inside⟩⟩ := StrictCoherence.extend_remainder real.R st.prefixArrow.map T.prefixArrow.map
      (inclusion G (Nat.le_succ n)) st.pos hsn (Nat.lt_succ_self n) (principal A d) corner
    let a := Arrow.ofEmb v (Nat.lt_trans hsn (Nat.lt_succ_self n))
    refine ⟨a,rfl,(sc a r A).mpr ⟨?_⟩⟩
    exact (both.2.iso.trans ((ident (principal A d)).prod (intervalIso D L G n (n+1) (Nat.lt_succ_self n)))).trans inside

end FaithfulBorel.ExactImage
