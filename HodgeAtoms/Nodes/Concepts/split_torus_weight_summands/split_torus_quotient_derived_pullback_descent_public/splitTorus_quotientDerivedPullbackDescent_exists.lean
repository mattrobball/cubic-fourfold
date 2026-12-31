module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.QuotientDerivedPullbackDescentData
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.labelled_descent

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

namespace HodgeAtoms

universe u







/-- For a split torus `T = 𝔾_{m,S}^r` acting coherently on a Deligne–Mumford stack `Y` over a
scheme `S`, a coherent trivialization of this action, and an algebraic quotient stack `Q = [Y/T]`,
the quotient morphism `q : Y ⟶ Q` is representable smooth. Its derived atlas pullback
`Lq^* : D_qc(Q) ⥤ D_qc(Y)` has natural action-groupoid descent on `T ×_S Y`. After transporting
equivariance through the chosen trivialization, this descent agrees with the labelled
automorphism induced by the quotient groupoid: after the derived atlas-restriction comparison,
the descent map followed by that comparison equals the comparison followed by the labelled map.
The descent data satisfy the unit diagram on `Y` and cocycle diagram on `(T ×_S T) ×_S Y`. -/
@[blueprint "split_torus_quotient_derived_pullback_descent"]
theorem splitTorus_quotientDerivedPullbackDescent_exists {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A)
    (hQ : IsAlgebraicStack
      (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X) :
    Nonempty (QuotientDerivedPullbackDescentData r Y hY triv Q hQ) := by
  exact splitTorus_quotientDerivedPullbackDescent_of_label r Y hY triv Q hQ

end HodgeAtoms
