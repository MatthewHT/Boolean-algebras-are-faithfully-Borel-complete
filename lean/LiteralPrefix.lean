import ErrorCollapse
import Presentations

namespace ZeroLength

def restrict (G : FaithfulBorel.Graph) (n : Nat) : Graph n where
  edge i j := G.adj i.val j.val
  symm := fun _ _ h => G.symm h
  loopless := fun i => G.loopless i.val

def inc (G : FaithfulBorel.Graph) {m n : Nat} (h : m ≤ n) :
    Emb (restrict G m) (restrict G n) where
  map i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  injective := fun _ _ e => Fin.ext (congrArg (fun x : Fin n => x.val) e)
  induced := fun _ _ => Iff.rfl

theorem inc_comp (G : FaithfulBorel.Graph) {a b c : Nat} (h : a ≤ b) (k : b ≤ c) :
    (inc G h).thenEmb (inc G k) = inc G (Nat.le_trans h k) := rfl

def stepLabel {M : Type} [Add M] (C : MismatchCode M) (G : FaithfulBorel.Graph) (n : Nat) :=
  C.label (inc G (Nat.le_succ n))

end ZeroLength
