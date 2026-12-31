module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

/-- Unfolding equation for `splitTorusDerivedProjectionIso`: it is the derived projection-formula
isomorphism of `splitTorusProjectionFormula`. -/
theorem splitTorusDerivedProjectionIso_eq {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules Y.X))
    (hK : IsDmSmallQcoh hY K) :
    splitTorusDerivedProjectionIso r Y hY K hK =
      (splitTorusProjectionFormula r Y hY).derivedProjectionIso K hK := by
  rfl

end HodgeAtoms
