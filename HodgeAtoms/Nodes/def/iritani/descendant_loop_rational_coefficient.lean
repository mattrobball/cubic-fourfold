module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.descendantLoopModule
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.monomialCoefficient_eq_zero
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.formal_loop_operations

public noncomputable section

open HodgeAtoms.FormalLoop
open scoped DirectSum

namespace HodgeAtoms

/-- The rational representative of the `Q^d t^μ` coefficient of `f`, as specified by
its Laurent expansion in powers of `z` at infinity. -/
@[blueprint "descendant_loop_rational_coefficient"]
def DescendantLoopRationalCoefficient
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (co : DescendantCoordinates (BorelPiece Y)) {D : Type} [AddCommMonoid D]
    (degree : D →+ ℤ) (energy : D →+ ℝ) (level : ℤ → ℕ)
    (f : descendantLoopModule co degree energy level) (d : D) (μ : BulkIndex co.weight)
    (v : LocalizedBorelLoopCohomology Y ℂ) : Prop :=
  BorelLoopExpansionAtInfinity Y ℂ v fun n =>
    loopCoefficient _ _ _ degree energy _ level
      (monomialCoefficient co.weight (⨁ j, BorelPiece Y j) μ)
      (bulkLevel μ) (monomialCoefficient_eq_zero (BorelPiece Y) co.weight μ) d n f

end HodgeAtoms
