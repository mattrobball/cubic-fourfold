module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- A monomial-normalized split-torus projection-formula package satisfies the module-level
monomial compatibility condition. -/
theorem isMonomialNormalized_moduleFormulaMatchesMonomials {S : Scheme.{u}} {r : ℕ}
    {Y : StackOver S} {hY : IsDeligneMumford Y.X}
    {pf : SplitTorusProjectionFormulaData r Y hY}
    (h : SplitTorusProjectionFormulaData.IsMonomialNormalized pf) :
    SplitTorusProjectionFormulaData.ModuleFormulaMatchesMonomials pf :=
  h.2

/-- Unfolding characterization of `SplitTorusProjectionFormulaData.IsMonomialNormalized`. -/
theorem isMonomialNormalized_iff {S : Scheme.{u}} {r : ℕ}
    {Y : StackOver S} {hY : IsDeligneMumford Y.X}
    (pf : SplitTorusProjectionFormulaData r Y hY) :
    SplitTorusProjectionFormulaData.IsMonomialNormalized pf ↔
      SplitTorusProjectionFormulaData.DerivedUnitMatchesMonomials pf ∧
        SplitTorusProjectionFormulaData.ModuleFormulaMatchesMonomials pf :=
  Iff.rfl

end HodgeAtoms
