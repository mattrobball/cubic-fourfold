module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_ordinary_potential
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_ordinary_potential
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

open scoped Classical in
/-- The complex Novikov potential has the signed descendant word coefficients. -/
@[blueprint "complex_ordinary_novikov_potential_coeff"]
theorem complexOrdinaryNovikovPotential_coeff (Y : SmoothProjectiveComplexVariety)
    {J : Type*} [LinearOrder J]
    (insertion : J → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (power : J → ℕ) (odd : J → Bool)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    (degree : J → ℕ) (homogeneous : ∀ j, ∃ c, insertion j = DirectSum.of _ (degree j) c)
    (m : J →₀ ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) :
    (complexOrdinaryNovikovPotential Y insertion power odd N A hA degree homogeneous m).val.coeff d =
      descendantBulkCoefficient odd m fun word =>
        if d = 0 ∧ word.length < 3 then 0 else
          (-1 : ℂ) ^ (word.map power).sum *
            complexDescendantCorrelator Y word.length (fun i => power (word.get i)) d
              (fun i => insertion (word.get i)) := by
  rfl

end HodgeAtoms
