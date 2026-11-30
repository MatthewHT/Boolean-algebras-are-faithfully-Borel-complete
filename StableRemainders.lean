import Std

namespace FaithfulBorel

/-- A tag in a separate interval can be cancelled whenever each normal
    form appends the same final part. These two normal-form equations are
    hypotheses about the proposed finite-embedding monoid. -/
theorem cancel_separated_tag {M Part : Type} [Add M]
    (normal : M → List Part)
    (detect : ∀ {x y}, normal x = normal y → x = y)
    (x y t : M) (tag : Part)
    (nx : normal (x + t) = normal x ++ [tag])
    (ny : normal (y + t) = normal y ++ [tag])
    (h : x + t = y + t) : x = y := by
  apply detect
  have hx : normal x ++ [tag] = normal y ++ [tag] := nx.symm.trans ((congrArg normal h).trans ny)
  simpa using hx

/-- The stable-factor calculation needed to recover the composites in
    Lemma 4.3. Here A is intended to be the isomorphism classes of
    Boolean algebras, with addition given by product. D and E are the
    two successive complementary factors. The only stable-factor
    equations needed use t and b + t as stabilizers. -/
theorem labels_compose_of_stable_factors {M A : Type} [Add M] [Add A]
    (labelAssoc : ∀ a b c : M, (a + b) + c = a + (b + c))
    (productAssoc : ∀ u v w : A, (u + v) + w = u + (v + w))
    (realize : M → A)
    (product : ∀ u v, realize (u + v) = realize u + realize v)
    (reflectsLabels : ∀ {u v}, realize u = realize v → u = v)
    (a b c t : M) (D E : A)
    (wholeBlock : D + E = realize c)
    (firstFactor : D + realize (b + t) = realize (a + (b + t)))
    (secondFactor : E + realize t = realize (b + t))
    (cancelTag : c + t = (a + b) + t → c = a + b) :
    c = a + b := by
  apply cancelTag
  apply reflectsLabels
  calc
    realize (c + t) = realize c + realize t := product _ _
    _ = (D + E) + realize t := congrArg (fun r => r + realize t) wholeBlock.symm
    _ = D + (E + realize t) := productAssoc _ _ _
    _ = D + realize (b + t) := congrArg (fun r => D + r) secondFactor
    _ = realize (a + (b + t)) := firstFactor
    _ = realize ((a + b) + t) := congrArg realize (labelAssoc a b t).symm

end FaithfulBorel
