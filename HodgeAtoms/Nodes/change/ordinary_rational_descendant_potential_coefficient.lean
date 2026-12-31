module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Pointwise

@[expose] public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Coefficient of the ordinary descendant potential at rational cohomology
insertions, with Iritani's evaluation at `-ψ` at every marking. The parity
assigned to a label must agree with the cohomological degree of every nonzero
component of its insertion. -/
@[blueprint "ordinary_rational_descendant_potential_coefficient"]
def ordinaryRationalDescendantPotentialCoefficient
    (Y : SmoothProjectiveComplexVariety) {J : Type*} [LinearOrder J]
    (insertion : J → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
    (power : J → ℕ) (odd : J → Bool)
    (_compat : ∀ j r, insertion j r ≠ 0 → odd j = decide (r % 2 = 1))
    (d : effectiveNumericalCurveClasses Y.structureMap) (m : J →₀ ℕ) : ℚ := by
  classical
  exact descendantBulkCoefficient odd m fun word =>
    if d = 0 ∧ word.length < 3 then 0 else
      let k (i : Fin word.length) := power (word.get i)
      (-1 : ℚ) ^ (word.map power).sum *
        (descendantCorrelators Y word.length k).2 d (fun i => insertion (word.get i))

end HodgeAtoms
