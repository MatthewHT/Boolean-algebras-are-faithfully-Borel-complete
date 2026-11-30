import Presentations

namespace FaithfulBorel

/- The projection of an isomorphism-witness relation can be analytic without
   being Borel. We isolate the classical separation theorem used below. -/
structure Witness where
  target : BACode
  source : Graph
  f : Nat → Nat
  g : Nat → Nat

inductive WitnessCylinder : (Witness → Prop) → Prop where
  | source (p) (hp : graphSpace.measurable p) : WitnessCylinder (fun w => p w.source)
  | target (p) (hp : baSpace.measurable p) : WitnessCylinder (fun w => p w.target)
  | forward (i j : Nat) : WitnessCylinder (fun w => w.f i = j)
  | backward (i j : Nat) : WitnessCylinder (fun w => w.g i = j)

def witnessSpace := SigmaSpace.generated WitnessCylinder
def project (p : Witness → Prop) (B : BACode) := ∃ w, p w ∧ w.target = B

/-- The instance of Lusin's analytic separation theorem used for composition:
    disjoint projections of Borel sets in this product have a Borel separator. -/
def ProjectionSeparation : Prop :=
  ∀ p q, witnessSpace.measurable p → witnessSpace.measurable q →
    (∀ B, project p B → project q B → False) →
    ∃ s, baSpace.measurable s ∧ (∀ B, project p B → s B) ∧ (∀ B, project q B → ¬ s B)

def witnesses (F : Graph → BACode) (w : Witness) : Prop :=
  (∀ i, w.g (w.f i) = i) ∧ (∀ i, w.f (w.g i) = i) ∧
    ∀ i j, (F w.source).le i j ↔ w.target.le (w.f i) (w.f j)

private theorem witnesses_measurable {F : Graph → BACode} (hF : SigmaSpace.Map graphSpace baSpace F) :
    witnessSpace.measurable (witnesses F) := by
  have hf i j : witnessSpace.measurable (fun w => w.f i = j) :=
    SigmaSpace.ofAtom (.forward i j)
  have hg i j : witnessSpace.measurable (fun w => w.g i = j) :=
    SigmaSpace.ofAtom (.backward i j)
  apply witnessSpace.inter
  · apply witnessSpace.allNat
    intro i
    apply witnessSpace.congr (witnessSpace.union (fun j => witnessSpace.inter (hf i j) (hg j i)))
    exact fun w => ⟨fun ⟨_, e, h⟩ => e.symm ▸ h, fun h => ⟨_, rfl, h⟩⟩
  apply witnessSpace.inter
  · apply witnessSpace.allNat
    intro i
    apply witnessSpace.congr (witnessSpace.union (fun j => witnessSpace.inter (hg i j) (hf j i)))
    exact fun w => ⟨fun ⟨_, e, h⟩ => e.symm ▸ h, fun h => ⟨_, rfl, h⟩⟩
  apply witnessSpace.allNat
  intro i
  apply witnessSpace.allNat
  intro j
  apply witnessSpace.iffSet
  · exact SigmaSpace.ofAtom (.source _ (hF _ (measurable_order i j)))
  have ht a b : witnessSpace.measurable (fun w => w.target.le a b) :=
    SigmaSpace.ofAtom (.target _ (measurable_order a b))
  apply witnessSpace.congr (witnessSpace.union (fun a => witnessSpace.union (fun b =>
    witnessSpace.inter (hf i a) (witnessSpace.inter (hf j b) (ht a b)))))
  exact fun w => ⟨fun ⟨_, _, e, d, h⟩ => e.symm ▸ d.symm ▸ h, fun h => ⟨_, _, rfl, rfl, h⟩⟩

private theorem project_iff (F : Graph → BACode) (p : Graph → Prop) (B : BACode) :
    project (fun w => p w.source ∧ witnesses F w) B ↔ SatImage BAEq F p B := by
  constructor
  · rintro ⟨w, ⟨h, h₁, h₂, h₃⟩, rfl⟩
    exact ⟨_, h, ⟨⟨_, _, h₁, h₂, h₃⟩⟩⟩
  · rintro ⟨G, h, ⟨i⟩⟩
    exact ⟨⟨B, G, i.f, i.g⟩, ⟨h, i.left_inv, i.right_inv, i.order_iff⟩, rfl⟩

/-- Saturated images of invariant Borel subclasses are Borel under a faithful
    reduction. The only descriptive-set-theoretic input here is separation. -/
theorem saturated_subclass_measurable (sep : ProjectionSeparation) {F : Graph → BACode}
    (hF : IsFaithfulReduction graphSpace baSpace GraphEq BAEq F)
    {p : Graph → Prop} (hp : graphSpace.measurable p)
    (invariant : ∀ G H, GraphEq G H → p G → p H) :
    baSpace.measurable (SatImage BAEq F p) := by
  classical
  let good := fun w : Witness => p w.source ∧ witnesses F w
  let bad := fun w : Witness => (¬ p w.source) ∧ witnesses F w
  have hgood : witnessSpace.measurable good :=
    witnessSpace.inter (SigmaSpace.ofAtom (.source _ hp)) (witnesses_measurable hF.borel)
  have hbad : witnessSpace.measurable bad :=
    witnessSpace.inter (SigmaSpace.ofAtom (.source _ (graphSpace.compl hp))) (witnesses_measurable hF.borel)
  have disjoint : ∀ B, project good B → project bad B → False := by
    intro B a b
    obtain ⟨G, hg, ⟨i⟩⟩ := (project_iff F p B).mp a
    obtain ⟨H, hh, ⟨j⟩⟩ := (project_iff F (fun G => ¬ p G) B).mp b
    exact hh (invariant _ _ ((hF.iso_iff _ _).mpr ⟨i.trans j.symm⟩) hg)
  obtain ⟨s, hs, hpos, hneg⟩ := sep good bad hgood hbad disjoint
  apply baSpace.congr (baSpace.inter hF.range_borel hs)
  intro B
  constructor
  · rintro ⟨⟨G, _, i⟩, h⟩
    by_cases hG : p G
    · exact ⟨G, hG, i⟩
    · exact False.elim (hneg B ((project_iff F (fun T => ¬ p T) B).mpr ⟨G, hG, i⟩) h)
  · intro h
    obtain ⟨G, hG, i⟩ := h
    exact ⟨⟨G, trivial, i⟩, hpos B ((project_iff F p B).mpr ⟨G, hG, i⟩)⟩

theorem completeness_of_graph_reduction (graphs : FaithfullyBorelComplete graphSpace GraphEq)
    (sep : ProjectionSeparation) {F : Graph → BACode}
    (hF : IsFaithfulReduction graphSpace baSpace GraphEq BAEq F) :
    FaithfullyBorelComplete baSpace BAEq := by
  intro K
  obtain ⟨g, hg⟩ := graphs K
  refine ⟨fun x => F (g x), ⟨fun p hp => hg.borel _ (hF.borel p hp),
    fun x y => (hg.iso_iff x y).trans (hF.iso_iff _ _), ?_⟩⟩
  let p := SatImage GraphEq g (fun _ => True)
  have invariant : ∀ G H, GraphEq G H → p G → p H := by
    rintro G H ⟨i⟩ ⟨x, _, ⟨j⟩⟩
    exact ⟨x, trivial, ⟨j.trans i⟩⟩
  apply baSpace.congr (saturated_subclass_measurable sep hF hg.range_borel invariant)
  intro B
  constructor
  · rintro ⟨G, ⟨x, _, i⟩, ⟨j⟩⟩
    obtain ⟨k⟩ := (hF.iso_iff _ _).mp i
    exact ⟨x, trivial, ⟨k.trans j⟩⟩
  · rintro ⟨x, _, i⟩
    exact ⟨g x, ⟨x, trivial, ⟨⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩⟩⟩, i⟩

end FaithfulBorel
