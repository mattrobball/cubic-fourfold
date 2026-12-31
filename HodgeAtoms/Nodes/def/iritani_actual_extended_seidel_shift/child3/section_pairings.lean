module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.kronecker_bridge
import HodgeAtoms.Nodes.Quantum.NumericalDegreeSeparation
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped AlgebraicGeometry
namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "C₂" => ModuleCat.of ℂ ℂ

/-- Two effective numerical curve classes that have the same pairing against every complex
degree-two cohomology class on the complex points for one represented homology class each are
equal. -/
theorem seidelSection_numerical_of_pairings (Y : SmoothProjectiveComplexVariety)
    (q q' : effectiveNumericalCurveClasses Y.structureMap)
    (β β' : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over q)
    (hβ' : β' ∈ representedStableMapHomologyClasses Y.over q')
    (hpair : let X := TopCat.of (ComplexPoint Y.over)
      ∀ ξ : X.singularCohomology C₂ ℂ C₂ 2,
        (X.singularKronecker (R := C₂) (M := C₂) ℂ 2 ξ).hom
          (integralToComplexHomology X 2
            (IntegralKronecker.homologyComparison X 2 β)) =
        (X.singularKronecker (R := C₂) (M := C₂) ℂ 2 ξ).hom
          (integralToComplexHomology X 2
            (IntegralKronecker.homologyComparison X 2 β'))) :
    q = q' := by
  have hq : q.val = q'.val := by
    apply degreeOnNumericalQuotient_jointly_injective Y
    funext L
    change degreeOnNumericalQuotient Y.over.hom L q.val =
      degreeOnNumericalQuotient Y.over.hom L q'.val
    let _ := ComplexPoint.secondCountableTopology Y.over
    let d := TopologicalSpace.dim Y.over.left
    have : SmoothOfRelativeDimension d (Y.over.left ↘ Sℂ) :=
      inferInstanceAs (SmoothOfRelativeDimension d Y.over.hom)
    have : IsProper (Y.over.left ↘ Sℂ) := inferInstanceAs (IsProper Y.over.hom)
    let X := TopCat.of (ComplexPoint Y.over)
    let a := algebraicLineBundleFirstChernClass Y.over d L
    have hpβ : degreeOnNumericalQuotient Y.over.hom L q.val =
        (X.integralKronecker 2
          ((X.integralCohomologyEquiv 2).symm ((cochainModelComparison ℤ X 2).hom a)))
          (IntegralKronecker.homologyComparison X 2 β) := by
      obtain ⟨n, F, hF⟩ := hβ
      exact (congrArg (degreeOnNumericalQuotient Y.over.hom L) hF).symm.trans
        (stableMapPointImageCycle_pairing Y.over d L F)
    have hpβ' : degreeOnNumericalQuotient Y.over.hom L q'.val =
        (X.integralKronecker 2
          ((X.integralCohomologyEquiv 2).symm ((cochainModelComparison ℤ X 2).hom a)))
          (IntegralKronecker.homologyComparison X 2 β') := by
      obtain ⟨n, F, hF⟩ := hβ'
      exact (congrArg (degreeOnNumericalQuotient Y.over.hom L) hF).symm.trans
        (stableMapPointImageCycle_pairing Y.over d L F)
    rw [IntegralKronecker.pairing_eq_singularKronecker] at hpβ hpβ'
    have hpair_a := hpair (complexIntegralClass X 2 a)
    have hbridgeβ := singularKronecker_complexIntegralClass_integralToComplexHomology X 2 a
      (IntegralKronecker.homologyComparison X 2 β)
    have hbridgeβ' := singularKronecker_complexIntegralClass_integralToComplexHomology X 2 a
      (IntegralKronecker.homologyComparison X 2 β')
    rw [hbridgeβ, hbridgeβ'] at hpair_a
    have hcast :
        ((X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ 2
          ((cochainModelComparison ℤ X 2).hom a)).hom
          (IntegralKronecker.homologyComparison X 2 β) : ℂ) =
        ((X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ 2
          ((cochainModelComparison ℤ X 2).hom a)).hom
          (IntegralKronecker.homologyComparison X 2 β') : ℂ) := by
      simpa only [Int.coe_castRingHom] using hpair_a
    have hint :
        (X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ 2
          ((cochainModelComparison ℤ X 2).hom a)).hom
          (IntegralKronecker.homologyComparison X 2 β) =
        (X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ 2
          ((cochainModelComparison ℤ X 2).hom a)).hom
          (IntegralKronecker.homologyComparison X 2 β') :=
      Int.cast_injective hcast
    rw [hpβ, hpβ']
    exact hint
  exact Subtype.ext hq

end HodgeAtoms
