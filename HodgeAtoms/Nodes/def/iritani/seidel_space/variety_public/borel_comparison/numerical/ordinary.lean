module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree.api
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.curve_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class_helpers
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeConjecture.Mathlib.Topology.KrullDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

/-- Evaluation of an effective homology class on a line bundle agrees with
evaluation of its numerical image on that bundle. -/
theorem homologicalCurveDegree_eq_degreeOnNumericalQuotient
    (Y : SmoothProjectiveComplexVariety) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (β : ↥(projectiveEffectiveCurveHomology Y.over)) :
    homologicalCurveDegree Y L β =
      degreeOnNumericalQuotient Y.over.hom L (integralToNumericalCurveClass Y.over β) := by
  classical
  have : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  let P := projectiveEffectiveCurveHomology Y.over
  let d := (degreeOnNumericalQuotient Y.over.hom L).comp (integralToNumericalCurveClass Y.over)
  have aux (x) (hx : x ∈ AddSubmonoid.closure {v | IsOrientedProjectiveCurveImage Y.over v}) :
      ∀ h : x ∈ P, homologicalCurveDegree Y L ⟨x, h⟩ = d ⟨x, h⟩ := by
    induction hx using AddSubmonoid.closure_induction with
    | zero =>
      intro h
      change homologicalCurveDegree Y L 0 = d 0
      rw [map_zero, map_zero]
    | add x y hx hy ix iy =>
      intro h
      rw [← projectiveEffectiveCurveHomology_def] at hx hy
      change homologicalCurveDegree Y L (⟨x, hx⟩ + ⟨y, hy⟩) = d (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, map_add, ix hx, iy hy]
    | mem x hx =>
      intro h
      obtain ⟨C, hConnected, hSmooth, hProjective, f, c, hc, rfl⟩ :=
        isOrientedProjectiveCurveImage_iff.mp hx
      have : ConnectedSpace C.left := hConnected
      have : SmoothOfRelativeDimension 1 C.hom := hSmooth
      have : IsProjective C.hom := hProjective
      have : AlgebraicGeometry.IsNoetherian C.left :=
        TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
      have : SecondCountableTopology (ComplexPoint C) :=
        generalAnalyticLineBundle_finite_type_second_countable C
      have : AlgebraicGeometry.Smooth C.hom :=
        AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := 1) C.hom
      have : AlgebraicGeometry.IsReduced C.left := isReduced_of_smooth C.hom
      have : IrreducibleSpace C.left := irreducibleSpace_of_smooth_connectedSpace C.hom
      have : AlgebraicGeometry.IsIntegral C.left :=
        AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced C.left
      have hcurve : Order.krullDim (C.left : Type) = (1 : WithBot ℕ∞) := by
        simpa using AlgebraicGeometry.SmoothOfRelativeDimension.orderKrullDim_eq_complex
          (f := C.hom) (d := 1)
      have hTopEq : topologicalKrullDim C.left = 1 := by
        rw [topologicalKrullDim_eq_krullDim, hcurve]
      have : C.left.IsCurveOver ℂ :=
        AlgebraicGeometry.Scheme.isCurveOver_iff.mpr
          ⟨inferInstanceAs (AlgebraicGeometry.IsIntegral C.left),
            inferInstanceAs (AlgebraicGeometry.IsProper C.hom), hTopEq⟩
      have : AlgebraicGeometry.IsProper (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (AlgebraicGeometry.IsProper Y.over.hom)
      dsimp only [d, AddMonoidHom.comp_apply]
      rw [integralToNumericalCurveClass_apply_generator Y.over C f c hc,
        numericalCurveClassOfMap_mk, degreeOnNumericalQuotient_mk,
        homologicalCurveDegree_apply, NumericalDivisorClass.complexHomologyPairing_mk,
        ← IntegralKronecker.pairing_naturality 2 (TopCat.ofHom (Point.continuousMap f))
          (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) L)
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
        IntegralKronecker.pairing_eq_singularKronecker]
      simp only [AddEquiv.apply_symm_apply]
      rw [algebraicLineBundleFirstChernClass_pullback C Y.over 1
        (TopologicalSpace.dim Y.scheme) f L,
        (integral_complex_fundamental_class 1 C).unique hc
          (integral_complex_fundamental_class 1 C).exists.choose_spec,
        normalizedCurveDegree C ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)]
      exact (curveImageCyclePairing C.left Y.over.left f.left f.w L).symm
  exact aux β.val (by rw [← projectiveEffectiveCurveHomology_def]; exact β.property) β.property

end HodgeAtoms
