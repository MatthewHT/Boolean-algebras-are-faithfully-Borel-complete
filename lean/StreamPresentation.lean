import Regroup

namespace FaithfulBorel.Regroup
open OnePoint

/-- An existing Boolean algebra whose elements have exactly the
eventually zero or eventually one streams as their coordinates. -/
structure Presentation (A : BACode) (B : Family) where
  read : Nat → Stream B
  tail : ∀ x, Section (fun n => ((read x) n).val)
  onto : ∀ s : Stream B, Section (fun n => (s n).val) → ∃ x, read x = s
  inj : ∀ {x y}, read x = read y → x = y
  order_iff : ∀ x y, A.le x y ↔ ∀ n, B.le n ((read x) n).val ((read y) n).val

noncomputable def graphPresentation (F : Factors) (L : FactorLaws F) (G : Graph) :
    Presentation (graphSum F L G) (family F G) where
  read := present F G
  tail := present_tail F G
  onto := present_onto F G
  inj := present_inj F G
  order_iff _ _ := Iff.rfl

namespace Presentation

private noncomputable def write {A : BACode} {B : Family} (P : Presentation A B)
    (s : Stream B) (hs : Section (fun n => (s n).val)) := Classical.choose (P.onto s hs)

private theorem read_write {A : BACode} {B : Family} (P : Presentation A B)
    (s : Stream B) (hs : Section (fun n => (s n).val)) : P.read (write P s hs) = s :=
  Classical.choose_spec (P.onto s hs)

/-- Transfer two arbitrary presentations through a common refinement. -/
noncomputable def transferBetween {A T : BACode} {B U : Family} (P : Presentation A B)
    (Q : Presentation T U) (w : CommonRefinement B U) : BAIso A T := by
  let f := fun i => Q.write (applyBlocks w.right.backward (applyBlocks w.left.forward (P.read i)))
    (same_tail _ _ (same_tail _ _ (P.tail i)))
  let g := fun j => P.write (applyBlocks w.left.backward (applyBlocks w.right.forward (Q.read j)))
    (same_tail _ _ (same_tail _ _ (Q.tail j)))
  have hf (i : Nat) : Q.read (f i) = applyBlocks w.right.backward (applyBlocks w.left.forward (P.read i)) :=
    Q.read_write _ _
  have hg (j : Nat) : P.read (g j) = applyBlocks w.left.backward (applyBlocks w.right.forward (Q.read j)) :=
    P.read_write _ _
  refine ⟨f,g,?_,?_,?_⟩
  · intro i
    apply P.inj
    rw [hg, hf, reverse_apply _ _ w.right.right, reverse_apply _ _ w.left.left]
  · intro j
    apply Q.inj
    rw [hf, hg, reverse_apply _ _ w.left.right, reverse_apply _ _ w.right.left]
  · intro i j
    rw [P.order_iff, Q.order_iff]
    change streamLe B (P.read i) (P.read j) ↔ streamLe U (Q.read (f i)) (Q.read (f j))
    rw [hf, hf, apply_order w.right, reverse_apply _ _ w.right.right, reverse_apply _ _ w.right.right]
    exact apply_order w.left _ _

/-- Identify a candidate range algebra with an actual graph sum once
its cofinal difference factors furnish the source presentation. -/
noncomputable def isoOfRefinement {A : BACode} {B : Family} {F : Factors} {G : Graph}
    (p : Presentation A B) (L : FactorLaws F) (w : CommonRefinement B (family F G)) :
    BAIso A (graphSum F L G) :=
  p.transferBetween (graphPresentation F L G) w

end Presentation
end FaithfulBorel.Regroup
