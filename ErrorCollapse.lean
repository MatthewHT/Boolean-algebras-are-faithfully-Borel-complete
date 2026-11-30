import ZeroLength

/-!
The mismatch relation of Section 3 strengthens the obstruction from
equal-size embeddings. Two nonisomorphic intermediates of the same size
force a composite to absorb the zero-length error. Under a mismatch at
its endpoint, its label then equals the error for its entire length.
-/
namespace ZeroLength

def GraphIsoAt {b : Nat} (U V : Graph b) : Prop :=
  ∃ e : Emb U V, ∀ y, ∃ x, e.map x = y

def Emb.ident {b : Nat} (U : Graph b) : Emb U U where
  map := id
  injective := fun _ _ h => h
  induced := fun _ _ => Iff.rfl

theorem Emb.then_ident {a b : Nat} {F : Graph a} {H : Graph b} (u : Emb F H) :
    u.thenEmb (Emb.ident H) = u := by cases u; rfl

theorem Emb.then_assoc {a b c d : Nat} {F : Graph a} {U : Graph b}
    {V : Graph c} {H : Graph d} (p : Emb F U) (q : Emb U V) (r : Emb V H) :
    (p.thenEmb q).thenEmb r = p.thenEmb (q.thenEmb r) := rfl

def FactorsThrough {a b c : Nat} {F : Graph a} {H : Graph c}
    (u : Emb F H) (U : Graph b) : Prop :=
  ∃ (p : Emb F U) (q : Emb U H), p.thenEmb q = u

/-- Only two of the paper's sum rules are needed: composition at equal
middle graphs, and an error at nonisomorphic middle graphs of the same size. -/
structure MismatchCode (M : Type) [Add M] extends Code M where
  err : Nat → M
  mismatch : ∀ {a b c : Nat} {F : Graph a} {U V : Graph b} {H : Graph c}
    (p : Emb F U) (q : Emb V H), ¬ GraphIsoAt U V → label p + label q = err (c - a)

section
variable {M : Type} [Add M] (C : MismatchCode M)
variable (comm : ∀ x y : M, x + y = y + x)
variable (assoc : ∀ x y z : M, (x + y) + z = x + (y + z))

private theorem label_add_endpoint {a b : Nat} {F : Graph a} {U : Graph b} (p : Emb F U) :
    C.label p + C.label (Emb.ident U) = C.label p :=
  (C.compose p (Emb.ident U)).symm.trans (congrArg _ p.then_ident)

include comm assoc in
theorem label_add_intermediate {a b c : Nat} {F : Graph a} {H : Graph c}
    (u : Emb F H) (U : Graph b) (hU : FactorsThrough u U) :
    C.label u + C.label (Emb.ident U) = C.label u := by
  obtain ⟨p, q, rfl⟩ := hU
  calc
    C.label (p.thenEmb q) + C.label (Emb.ident U) =
        C.label p + (C.label q + C.label (Emb.ident U)) := by rw [C.compose, assoc]
    _ = C.label p + (C.label (Emb.ident U) + C.label q) := by
      rw [comm (C.label q) (C.label (Emb.ident U))]
    _ = C.label (p.thenEmb q) := by
      rw [← assoc, label_add_endpoint, C.compose]

private theorem mismatched_identities {b : Nat} (U V : Graph b)
    (h : ¬ GraphIsoAt U V) : C.label (Emb.ident U) + C.label (Emb.ident V) = C.err 0 := by
  simpa using C.mismatch (Emb.ident U) (Emb.ident V) h

include comm assoc in
theorem label_add_zero_error {a b c : Nat} {F : Graph a} {H : Graph c}
    (u : Emb F H) (U V : Graph b) (hU : FactorsThrough u U) (hV : FactorsThrough u V)
    (hUV : ¬ GraphIsoAt U V) : C.label u + C.err 0 = C.label u := by
  rw [← mismatched_identities C U V hUV, ← assoc,
      label_add_intermediate C comm assoc u U hU, label_add_intermediate C comm assoc u V hV]

include assoc in
/-- Replacing the identity at the target by two mismatched identities
turns a zero-length error into the error for the length of the embedding. -/
theorem label_add_zero_error_at_endpoint {a c : Nat} {F : Graph a} {H : Graph c}
    (u : Emb F H) (H' : Graph c) (hH : ¬ GraphIsoAt H H') :
    C.label u + C.err 0 = C.err (c - a) := by
  rw [← mismatched_identities C H H' hH, ← assoc, label_add_endpoint]
  exact C.mismatch u (Emb.ident H') hH

include comm assoc in
theorem label_eq_error_of_two_factorizations {a b c : Nat} {F : Graph a} {H : Graph c}
    (u : Emb F H) (U V : Graph b) (H' : Graph c)
    (hU : FactorsThrough u U) (hV : FactorsThrough u V)
    (hUV : ¬ GraphIsoAt U V) (hH : ¬ GraphIsoAt H H') :
    C.label u = C.err (c - a) :=
  (label_add_zero_error C comm assoc u U V hU hV hUV).symm.trans
    (label_add_zero_error_at_endpoint C assoc u H' hH)

include comm assoc in
theorem label_eq_error_of_commuting_square {a b c : Nat}
    {F : Graph a} {U V : Graph b} {H : Graph c}
    (p : Emb F U) (q : Emb U H) (r : Emb F V) (s : Emb V H)
    (square : r.thenEmb s = p.thenEmb q)
    (H' : Graph c) (hUV : ¬ GraphIsoAt U V) (hH : ¬ GraphIsoAt H H') :
    C.label (p.thenEmb q) = C.err (c - a) :=
  label_eq_error_of_two_factorizations C comm assoc (p.thenEmb q) U V H'
    ⟨p, q, rfl⟩ ⟨r, s, square⟩ hUV hH

end
end ZeroLength
