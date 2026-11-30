import ScottTests
import StrictCountability
import RangeClass

namespace FaithfulBorel.ExactRange

open StrictPresentation (Arrow Emb)

/-- A nonempty labeled finite graph, as required for a positive prefix. -/
structure Stage where
  size : Nat
  graph : StrictPresentation.Graph size
  pos : 0 < size

def emptyGraph : StrictPresentation.Graph 0 where
  edge _ _ := False
  symm _ _ h := h
  loopless _ h := h

def Stage.prefixArrow (F : Stage) : Arrow :=
  .ofEmb (F := emptyGraph) (H := F.graph)
    ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ F.pos

def targetStage (u : Arrow) : Stage :=
  ⟨u.hi,u.target,Nat.lt_of_le_of_lt (Nat.zero_le _) u.strict⟩

def startsAt (F : Stage) (u : Arrow) : Prop :=
  (Sigma.mk F.size F.graph : (n : Nat) × StrictPresentation.Graph n) = ⟨u.lo,u.source⟩

abbrev Sentences := Arrow → ScottTests.OrderFormula 0

def block (S : Sentences) (u : Arrow) (x : Nat) (A : BACode) : Prop :=
  ScottTests.eval (S u) A x Fin.elim0

def ideal (S : Sentences) (a : Nat) (A : BACode) : Prop :=
  ∃ x, A.le a x ∧ ∃ F : Stage, block S F.prefixArrow x A

/-- The intrinsic equation d = z ∧ ¬x, for x below z. The second
    conjunct says that every common lower bound of x and d is bottom. -/
def difference (A : BACode) (x d z : Nat) : Prop :=
  IsJoin A.le x d z ∧ ∀ t, A.le t x → A.le t d → ∀ j, A.le t j

/-- Exact range criterion of the revised manuscript. The type test on d
    records the transition embedding itself. -/
def candidate (S : Sentences) (A : BACode) : Prop :=
  RangeClass.maximalIdeal (fun a b (B : BACode) => B.le a b) (ideal S) A ∧
    ∀ (x y : Nat) (F : Stage), block S F.prefixArrow x A → ideal S y A →
      ∃ z d, ideal S z A ∧ A.le x z ∧ A.le y z ∧ difference A x d z ∧
        ∃ u : Arrow, startsAt F u ∧ block S u d A

private def firstStage : Stage :=
  ⟨1, ⟨fun _ _ => False,fun _ _ h => h, fun _ h => h⟩, by decide⟩

private noncomputable def readArrow (k : Nat) : Arrow := by
  classical
  exact if h : ∃ u, StrictPresentation.arrowCode u = k then Classical.choose h
    else firstStage.prefixArrow

private theorem readArrow_onto (u : Arrow) : ∃ k, readArrow k = u := by
  classical
  have h : ∃ v, StrictPresentation.arrowCode v = StrictPresentation.arrowCode u := ⟨u,rfl⟩
  exact ⟨StrictPresentation.arrowCode u, by
    simp only [readArrow, dif_pos h]
    exact StrictPresentation.arrowCode_inj (Classical.choose_spec h)⟩

private theorem stages_onto (F : Stage) : ∃ k, targetStage (readArrow k) = F := by
  obtain ⟨k,hk⟩ := readArrow_onto F.prefixArrow
  exact ⟨k,by rw [hk]; cases F; rfl⟩

private theorem ex_index {I X : Type} (D : SigmaSpace X) (enum : Nat → I)
    (onto : ∀ i, ∃ k, enum k = i) {p : I → X → Prop} (hp : ∀ i, D.measurable (p i)) :
    D.measurable (fun x => ∃ i, p i x) := by
  apply D.congr (D.union (fun k => hp (enum k)))
  intro x
  constructor
  · exact fun ⟨k,hk⟩ => ⟨_,hk⟩
  · rintro ⟨i,hi⟩
    obtain ⟨k,rfl⟩ := onto i
    exact ⟨k,hi⟩

private theorem all_index {I X : Type} (D : SigmaSpace X) (enum : Nat → I)
    (onto : ∀ i, ∃ k, enum k = i) {p : I → X → Prop} (hp : ∀ i, D.measurable (p i)) :
    D.measurable (fun x => ∀ i, p i x) := by
  apply D.congr (D.allNat (fun k => hp (enum k)))
  intro x
  exact ⟨fun h i => by obtain ⟨k,rfl⟩ := onto i; exact h k, fun h k => h _⟩

theorem block_measurable (S : Sentences) (u : Arrow) (x : Nat) :
    baSpace.measurable (block S u x) := ScottTests.eval_measurable _ x Fin.elim0

theorem ideal_measurable (S : Sentences) (a : Nat) : baSpace.measurable (ideal S a) :=
  baSpace.union (fun x => baSpace.inter (measurable_order a x)
    (ex_index baSpace _ stages_onto (fun F => block_measurable S F.prefixArrow x)))

theorem difference_measurable (x d z : Nat) :
    baSpace.measurable (fun A => difference A x d z) :=
  baSpace.inter (baSpace.allNat (fun t => baSpace.iffSet (measurable_order z t)
    (baSpace.inter (measurable_order x t) (measurable_order d t))))
    (baSpace.allNat (fun t => baSpace.imp (measurable_order t x)
      (baSpace.imp (measurable_order t d) (baSpace.allNat (fun j => measurable_order t j)))))

theorem candidate_measurable (S : Sentences) : baSpace.measurable (candidate S) := by
  apply baSpace.inter
  · unfold RangeClass.maximalIdeal
    repeat' first
      | exact ideal_measurable S _
      | exact measurable_order _ _
      | exact baSpace.const False
      | apply baSpace.inter
      | apply baSpace.imp
      | apply baSpace.compl
      | apply baSpace.allNat <;> intro i
      | apply baSpace.union <;> intro i
  · apply baSpace.allNat; intro x
    apply baSpace.allNat; intro y
    apply all_index baSpace _ stages_onto; intro F
    apply baSpace.imp (block_measurable S F.prefixArrow x)
    apply baSpace.imp (ideal_measurable S y)
    apply baSpace.union; intro z
    apply baSpace.union; intro d
    apply baSpace.inter (ideal_measurable S z)
    apply baSpace.inter (measurable_order x z)
    apply baSpace.inter (measurable_order y z)
    apply baSpace.inter (difference_measurable x d z)
    exact ex_index baSpace readArrow readArrow_onto
      (fun u => baSpace.inter (baSpace.const (startsAt F u)) (block_measurable S u d))

private theorem allIso {A B : BACode} (e : BAIso A B) {p q : Nat → Prop}
    (h : ∀ x, p x ↔ q (e.f x)) : (∀ x, p x) ↔ (∀ y, q y) :=
  ⟨fun hp y => e.right_inv y ▸ (h _).mp (hp (e.g y)), fun hq _ => (h _).mpr (hq _)⟩

private theorem exIso {A B : BACode} (e : BAIso A B) {p q : Nat → Prop}
    (h : ∀ x, p x ↔ q (e.f x)) : (∃ x, p x) ↔ (∃ y, q y) :=
  ⟨fun ⟨_,hx⟩ => ⟨_,(h _).mp hx⟩, fun ⟨y,hy⟩ =>
    ⟨e.g y,(h _).mpr ((e.right_inv y).symm ▸ hy)⟩⟩

theorem block_iso (S : Sentences) {A B : BACode} (e : BAIso A B) (u : Arrow) (x : Nat) :
    block S u x A ↔ block S u (e.f x) B :=
  ScottTests.eval_iso e _ x _ _ (fun i => Fin.elim0 i)

theorem ideal_iso (S : Sentences) {A B : BACode} (e : BAIso A B) (a : Nat) :
    ideal S a A ↔ ideal S (e.f a) B :=
  exIso e (fun x => and_congr (e.order_iff a x) (exists_congr (fun F => block_iso S e F.prefixArrow x)))

theorem difference_iso {A B : BACode} (e : BAIso A B) (x d z : Nat) :
    difference A x d z ↔ difference B (e.f x) (e.f d) (e.f z) :=
  and_congr (allIso e (fun t => iff_congr (e.order_iff z t)
    (and_congr (e.order_iff x t) (e.order_iff d t))))
    (allIso e (fun t => imp_congr (e.order_iff t x) (imp_congr (e.order_iff t d)
      (allIso e (fun j => e.order_iff t j)))))

theorem candidate_iso (S : Sentences) {A B : BACode} (e : BAIso A B) :
    candidate S A ↔ candidate S B := by
  apply and_congr
  · unfold RangeClass.maximalIdeal
    repeat' first
      | exact ideal_iso S e _
      | exact e.order_iff _ _
      | exact Iff.rfl
      | apply and_congr
      | apply imp_congr
      | apply not_congr
      | apply allIso e <;> intro i
      | apply exIso e <;> intro i
  · apply allIso e; intro x
    apply allIso e; intro y
    apply forall_congr'; intro F
    apply imp_congr (block_iso S e _ x)
    apply imp_congr (ideal_iso S e y)
    apply exIso e; intro z
    apply exIso e; intro d
    exact and_congr (ideal_iso S e z) (and_congr (e.order_iff x z) (and_congr (e.order_iff y z)
      (and_congr (difference_iso e x d z) (exists_congr (fun u => and_congr Iff.rfl (block_iso S e u d))))))

/-- Prefix type after adjoining an exact transition factor. This is the
    local consequence of product additivity used by the recursion. -/
def LocalAdditivity (S : Sentences) (A : BACode) : Prop :=
  ∀ (F : Stage) (u : Arrow) (x d z : Nat), startsAt F u →
    block S F.prefixArrow x A → difference A x d z → block S u d A →
      block S (targetStage u).prefixArrow z A

structure Chain (S : Sentences) (A : BACode) where
  top : Nat → Nat
  stage : Nat → Stage
  arrow : Nat → Arrow
  part : Nat → Nat
  hasPrefix : ∀ k, block S (stage k).prefixArrow (top k) A
  nested : ∀ k, A.le (top k) (top (k+1))
  starts : ∀ k, startsAt (stage k) (arrow k)
  endsAt : ∀ k, targetStage (arrow k) = stage (k+1)
  isDifference : ∀ k, difference A (top k) (part k) (top (k+1))
  hasFactor : ∀ k, block S (arrow k) (part k) A
  cofinal : ∀ x, ideal S x A ↔ ∃ k, A.le x (top k)

private structure Node (S : Sentences) (A : BACode) where
  top : Nat
  stage : Stage
  type : block S stage.prefixArrow top A

noncomputable def chainOfCandidate {S : Sentences} {A : BACode}
    (h : candidate S A) (add : LocalAdditivity S A) : Chain S A := by
  classical
  have start : Nonempty (Node S A) := by
    obtain ⟨_,x,_,F,hF⟩ := h.1.1
    exact ⟨⟨x,F,hF⟩⟩
  have next (p : Node S A) (a : Nat) :
      ∃ (q : Node S A) (u : Arrow) (d : Nat), startsAt p.stage u ∧ targetStage u = q.stage ∧
      difference A p.top d q.top ∧ block S u d A ∧ A.le p.top q.top ∧
      (ideal S a A → A.le a q.top) := by
    have present : ideal S p.top A := ⟨p.top,A.boolean.refl _,p.stage,p.type⟩
    let y := if ideal S a A then a else p.top
    have hy : ideal S y A := by by_cases hh : ideal S a A <;> simp [y,hh,present]
    obtain ⟨z,d,_,hx,hyz,hd,u,hs,hb⟩ := h.2 p.top y p.stage p.type hy
    refine ⟨⟨z,targetStage u,add p.stage u p.top d z hs p.type hd hb⟩,u,d,hs,rfl,hd,hb,hx,?_⟩
    exact fun ha => by simpa only [y,if_pos ha] using hyz
  let node : Nat → Node S A := Nat.rec (Classical.choice start)
    (fun a p => Classical.choose (next p a))
  have step (k : Nat) : ∃ (u : Arrow) (d : Nat), startsAt (node k).stage u ∧
      targetStage u = (node (k+1)).stage ∧ difference A (node k).top d (node (k+1)).top ∧
      block S u d A ∧ A.le (node k).top (node (k+1)).top ∧
      (ideal S k A → A.le k (node (k+1)).top) :=
    Classical.choose_spec (next (node k) k)
  let arr := fun k => Classical.choose (step k)
  let part := fun k => Classical.choose (Classical.choose_spec (step k))
  have spec k := Classical.choose_spec (Classical.choose_spec (step k))
  refine {
    top := fun k => (node k).top, stage := fun k => (node k).stage, arrow := arr, part := part
    hasPrefix := fun k => (node k).type
    starts := fun k => (spec k).1, endsAt := fun k => (spec k).2.1
    isDifference := fun k => (spec k).2.2.1
    hasFactor := fun k => (spec k).2.2.2.1
    nested := fun k => (spec k).2.2.2.2.1
    cofinal := ?_ }
  intro x
  exact ⟨fun hx => ⟨x+1,(spec x).2.2.2.2.2 hx⟩,
    fun ⟨k,hk⟩ => ⟨_,hk,(node k).stage,(node k).type⟩⟩

private theorem typed_arrow (F H : Stage) (u : Arrow) (hs : startsAt F u)
    (ht : targetStage u = H) : ∃ (v : Emb F.graph H.graph) (lt : F.size < H.size),
      Arrow.ofEmb v lt = u := by
  obtain ⟨a,F,ha⟩ := F
  obtain ⟨b,c,U,V,w,hw⟩ := u
  change Sigma.mk a F = Sigma.mk b U at hs
  cases hs
  cases ht
  exact ⟨w,hw,rfl⟩

/-- The stored transition arrow can be used with the chain's actual endpoint
    graph types, without making a new choice of finite labels. -/
theorem Chain.typed_transition {S A} (c : Chain S A) (k : Nat) :
    ∃ (u : Emb (c.stage k).graph (c.stage (k+1)).graph) (h : (c.stage k).size < (c.stage (k+1)).size),
      Arrow.ofEmb u h = c.arrow k :=
  typed_arrow _ _ _ (c.starts k) (c.endsAt k)

end FaithfulBorel.ExactRange
