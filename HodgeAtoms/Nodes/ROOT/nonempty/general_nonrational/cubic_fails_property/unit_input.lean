module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.power_inputs
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

/-- Let `X` be a smooth projective scheme over `ℂ`, `T` its space of complex points and
`P ∈ H²(T; ℚ)`. The zeroth cup power of `P`, carried to `ULift ℚ` coefficients and then to
`ULift ℂ` coefficients by `complexCoefficients`, is the unit class of `H⁰(T; ULift ℂ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_fails_property.unit_input"]
theorem complexCoefficients_cupPower_zero (X : Over (Spec ↧ℂ))
    [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom]
    (P : (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) 2) :
    (complexCoefficients (ComplexPoint X) (2 * 0)).1.1
        ((actualComplexPointSingularCohomologyULiftIso X ℚ (2 * 0)).inv.hom
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1 0)) =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X))) := by
  have h := complexCoefficients_cupPower X P 0
  have h0 := (singularCohomologyCupPower (K := ℂ) (TopCat.of (ComplexPoint X))
    ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint X))).1).inv ≫
      (singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint X))).1.2 2 ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1).hom).hom P)).2.1
  have h2 := (actualComplexPointSingularCohomologyULiftIso X ℂ (2 * 0)).toLinearEquiv.symm_apply_apply
    ((complexCoefficients (ComplexPoint X) (2 * 0)).1.1
        ((actualComplexPointSingularCohomologyULiftIso X ℚ (2 * 0)).inv.hom
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1 0)))
  have h3 : (actualComplexPointSingularCohomologyULiftIso X ℂ 0).hom.hom
      ((complexCoefficients (ComplexPoint X) (2 * 0)).1.1
        ((actualComplexPointSingularCohomologyULiftIso X ℚ (2 * 0)).inv.hom
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1 0))) =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X)) :=
    h.trans (h0.trans (TopCat.singularCohomologyZeroOne_def (k := ℂ) _).symm)
  exact h2.symm.trans
    (congrArg (fun w => (actualComplexPointSingularCohomologyULiftIso X ℂ 0).inv.hom w) h3)

end HodgeAtoms
