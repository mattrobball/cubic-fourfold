module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.coefficient_cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.rational_hodge_tau_ceti_kronecker_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration.api.rationalIntegration_degreeComponent

@[expose] public section

open CategoryTheory AlgebraicTopology
open scoped MonoidalCategory DirectSum

namespace HodgeAtoms

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- Integration of a cup power commutes with extending rational coefficients to complex
coefficients. -/
@[blueprint "complex_top_integral.coefficient_power_integration"]
theorem complexIntegration_coefficientChange_cupPower
    (N : ℕ)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left]
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left]
    (P : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) :
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let change : ∀ (n : ℕ),
        T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n →
        T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n :=
      fun n a =>
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ T).1).inv ≫
          (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
            (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
              ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
                (singularCochainULiftIso ℂ T).1).hom).hom a
    let qPower := (singularCohomologyCupPower T P).1
    let cPower := (singularCohomologyCupPower T (change 2 P)).1
    integration N Y
      (DirectSum.of (β := fun k => AlgebraicTopology.Singular.Cohomology ℂ T k) (2 * N)
        ((cochainModelComparison ℂ T (2 * N)).symm.toLinearEquiv (cPower N))) =
      (algebraMap ℚ ℂ
        (rationalIntegration N Y
          (DirectSum.of (β := fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) (2 * N)
            ((cochainModelComparison ℚ T (2 * N)).symm.toLinearEquiv (qPower N))))) := by
  intro T change qPower cPower
  have hpow : cPower N = change (2 * N) (qPower N) :=
    (coefficient_cup_power T P N).symm
  have hch : change (2 * N) (qPower N) =
      rationalToComplexCohomology T (2 * N) (qPower N) :=
    (rationalToComplexCohomology_apply T (2 * N) (qPower N)).symm
  rw [hpow, hch, integration_eq_mixedKroneckerPairing,
    rationalIntegration_degreeComponent]
  simp only [DirectSum.of_eq_same]
  have hcancelC : (cochainModelComparison ℂ T (2 * N)).hom
      ((cochainModelComparison ℂ T (2 * N)).symm.toLinearEquiv
        (rationalToComplexCohomology T (2 * N) (qPower N))) =
      rationalToComplexCohomology T (2 * N) (qPower N) :=
    (cochainModelComparison ℂ T (2 * N)).toLinearEquiv.apply_symm_apply _
  have hcancelQ : (cochainModelComparison ℚ T (2 * N)).hom
      ((cochainModelComparison ℚ T (2 * N)).symm.toLinearEquiv (qPower N)) =
      qPower N :=
    (cochainModelComparison ℚ T (2 * N)).toLinearEquiv.apply_symm_apply _
  rw [hcancelC, rationalHodgeTauCetiKroneckerComparison, hcancelQ]
  exact ChernPairing.changeQC_mixedKronecker T (2 * N) (qPower N)
    (rationalFundamentalClass N Y)

end HodgeAtoms
