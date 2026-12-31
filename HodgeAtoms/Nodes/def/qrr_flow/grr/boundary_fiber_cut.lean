module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- An ordered presentation of a pointed curve over a field as a pushout of two pointed
curves at specified markings, retaining all other markings in the prescribed order. -/
structure QrrFibreCut {K : Type} [Field K] {n m k : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (Q : PointedPrestableFamily (Spec (.of K)) m)
    (D : PointedPrestableFamily (Spec (.of K)) k)
    (a : Fin n) (b : Fin m) (e : OneNodeMarks a b ≃ Fin k)
    (l : P.total ⟶ D.total) (r : Q.total ⟶ D.total) : Prop where
  po : IsPushout (P.marking a) (Q.marking b) l r
  left : l ≫ D.toBase = P.toBase
  right : r ≫ D.toBase = Q.toBase
  lm : ∀ t : {i // i ≠ a}, P.marking t.val ≫ l = D.marking (e (.inl t))
  rm : ∀ t : {i // i ≠ b}, Q.marking t.val ≫ r = D.marking (e (.inr t))

end HodgeAtoms
