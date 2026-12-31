module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.coefficient_cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

/-- Let `X` be a smooth projective scheme over `ℂ`, `T` its space of complex points and
`P ∈ H²(T; ℚ)`. Carrying `Pᵃ` to `ULift ℚ` coefficients, then to `ULift ℂ` coefficients by
`complexCoefficients`, and then to plain complex coefficients gives the cup power `(P_ℂ)ᵃ`,
where `P_ℂ` is the image of `P` under the coefficient map `ℚ → ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_fails_property.power_inputs"]
theorem complexCoefficients_cupPower (X : Over (Spec ↧ℂ))
    [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom]
    (P : (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) 2) (a : ℕ) :
    (actualComplexPointSingularCohomologyULiftIso X ℂ (2 * a)).hom.hom
      ((complexCoefficients (ComplexPoint X) (2 * a)).1.1
        ((actualComplexPointSingularCohomologyULiftIso X ℚ (2 * a)).inv.hom
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1 a))) =
      (singularCohomologyCupPower (K := ℂ) (TopCat.of (ComplexPoint X))
        ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint X))).1).inv ≫
          (singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint X))).1.2 2 ≫
            (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
              ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
                (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X))).1).hom).hom P)).1 a := by
  have h1 := (complexCoefficients (ComplexPoint X) (2 * a)).2.1
  have h2 := (rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint X))).2.2.1 (2 * a)
  have hcc : (complexCoefficients (ComplexPoint X) (2 * a)).1.1 =
      ((singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint X))).1.2
        (2 * a)).hom :=
    (congrArg Prod.fst h1).trans (congrArg (fun f => ModuleCat.Hom.hom f) h2)
  rw [hcc]
  exact coefficient_cup_power (TopCat.of (ComplexPoint X)) P a

end HodgeAtoms
