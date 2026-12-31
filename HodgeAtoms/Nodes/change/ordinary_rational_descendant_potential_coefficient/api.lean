module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_rational_descendant_potential_coefficient
import all HodgeAtoms.Nodes.change.ordinary_rational_descendant_potential_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

open scoped Classical in
/-- Unfolding equation for `ordinaryRationalDescendantPotentialCoefficient` in terms of
`descendantBulkCoefficient` and `descendantCorrelators`. -/
@[blueprint "ordinary_rational_descendant_potential_coefficient_eq"]
theorem ordinaryRationalDescendantPotentialCoefficient_eq
    (Y : SmoothProjectiveComplexVariety) {J : Type*} [LinearOrder J]
    (insertion : J → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
    (power : J → ℕ) (odd : J → Bool)
    (compat : ∀ j r, insertion j r ≠ 0 → odd j = decide (r % 2 = 1))
    (d : effectiveNumericalCurveClasses Y.structureMap) (m : J →₀ ℕ) :
    ordinaryRationalDescendantPotentialCoefficient Y insertion power odd compat d m =
      descendantBulkCoefficient odd m fun word =>
        if d = 0 ∧ word.length < 3 then 0 else
          let k (i : Fin word.length) := power (word.get i)
          (-1 : ℚ) ^ (word.map power).sum *
            (descendantCorrelators Y word.length k).2 d (fun i => insertion (word.get i)) := by
  rfl

end HodgeAtoms
