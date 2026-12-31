module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.kronecker_bridge
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.numerical.ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree.api
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open scoped AlgebraicGeometry
namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "C₂" => ModuleCat.of ℂ ℂ

/-- The same tangent class measures the Novikov degree of a stable map and
of any effective integral lift of a numerical class. -/
theorem novikovCurveDegree_eq_twice_tangentPairing (Y : SmoothProjectiveComplexVariety)
    (q : effectiveNumericalCurveClasses Y.structureMap)
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over q ∨
      ∃ b : ↥(projectiveEffectiveCurveHomology Y.over),
        b.val = β ∧ integralToNumericalCurveClass Y.over b = q.val) :
    letI := ComplexPoint.secondCountableTopology Y.over
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) (Y.over.left ↘ Sℂ) :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let X := TopCat.of (ComplexPoint Y.over)
    let d := TopologicalSpace.dim Y.over.left
    let L := tangentDeterminant (R := ℂ) (X := Y.over.left) d
    (novikovCurveDegree Y q : ℂ) = 2 *
      (X.singularKronecker (R := C₂) (M := C₂) ℂ 2
        (complexIntegralClass X 2 (algebraicLineBundleFirstChernClass Y.over d L))).hom
        (integralToComplexHomology X 2 (IntegralKronecker.homologyComparison X 2 β)) := by
  let _ := ComplexPoint.secondCountableTopology Y.over
  let d := TopologicalSpace.dim Y.over.left
  have : SmoothOfRelativeDimension d (Y.over.left ↘ Sℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension d Y.over.hom)
  have : IsProper (Y.over.left ↘ Sℂ) := inferInstanceAs (IsProper Y.over.hom)
  let L := tangentDeterminant (R := ℂ) (X := Y.over.left) d
  let X := TopCat.of (ComplexPoint Y.over)
  let a := algebraicLineBundleFirstChernClass Y.over d L
  have hp : degreeOnNumericalQuotient Y.over.hom L q.val =
      (X.integralKronecker 2
        ((X.integralCohomologyEquiv 2).symm ((cochainModelComparison ℤ X 2).hom a)))
        (IntegralKronecker.homologyComparison X 2 β) := by
    rcases hβ with ⟨n, f, hf⟩ | ⟨b, rfl, hb⟩
    · exact (congrArg (degreeOnNumericalQuotient Y.over.hom L) hf).symm.trans
        (stableMapPointImageCycle_pairing Y.over d L f)
    · rw [← hb, ← homologicalCurveDegree_eq_degreeOnNumericalQuotient,
        homologicalCurveDegree_apply, NumericalDivisorClass.complexHomologyPairing_mk]
      rfl
  rw [IntegralKronecker.pairing_eq_singularKronecker] at hp
  have hn : novikovCurveDegree Y q = 2 * degreeOnNumericalQuotient Y.over.hom L q.val :=
    actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree Y.over d q
  change (novikovCurveDegree Y q : ℂ) = 2 *
    (X.singularKronecker (R := C₂) (M := C₂) ℂ 2 (complexIntegralClass X 2 a)).hom
      (integralToComplexHomology X 2 (IntegralKronecker.homologyComparison X 2 β))
  rw [hn, Int.cast_mul, Int.cast_ofNat, hp,
    singularKronecker_complexIntegralClass_integralToComplexHomology]
  rfl

end HodgeAtoms
