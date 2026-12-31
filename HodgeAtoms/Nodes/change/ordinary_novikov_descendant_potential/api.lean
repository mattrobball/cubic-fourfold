module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_descendant_potential
import all HodgeAtoms.Nodes.change.ordinary_novikov_descendant_potential
public import HodgeAtoms.Nodes.change.ordinary_rational_descendant_potential_coefficient

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The coefficient of a curve class in the ordinary Novikov descendant potential
equals the complexification of the corresponding rational descendant potential coefficient. -/
@[blueprint "ordinary_novikov_descendant_potential_coeff"]
theorem ordinaryNovikovDescendantPotential_coeff (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    {J : Type*} [LinearOrder J]
    (insertion : J → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
    (power : J → ℕ) (odd : J → Bool)
    (compat : ∀ j r, insertion j r ≠ 0 → odd j = decide (r % 2 = 1))
    (m : J →₀ ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) :
    (ordinaryNovikovDescendantPotential Y N A hA insertion power odd compat m).val.coeff d =
      (ordinaryRationalDescendantPotentialCoefficient Y insertion power odd compat d m : ℚ) := by
  rfl

end HodgeAtoms
