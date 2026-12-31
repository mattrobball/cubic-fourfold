module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusProjectionFormula
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusProjectionFormula

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The chosen canonical split-torus projection-formula package is monomial-normalized. -/
theorem splitTorusProjectionFormula_isMonomialNormalized {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :
    SplitTorusProjectionFormulaData.IsMonomialNormalized
      (splitTorusProjectionFormula r Y hY) := by
  exact (splitTorus_projectionFormula_exists r Y hY).choose_spec

end HodgeAtoms
