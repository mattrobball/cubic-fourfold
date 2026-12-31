module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.divisor_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.rational_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.zero_set_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import TauCeti.Topology.VectorBundle.RestrictScalars

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- **The class of a smooth divisor.** Let `Y` be a smooth complex scheme of dimension `n = c + 1` with
compact Hausdorff complex points, and let `D` be an effective Cartier divisor in `Y` which is smooth
of dimension `c`. Then the pushforward of `1` along `D(ℂ) → Y(ℂ)`, for the fundamental classes
normalized by holomorphic charts, is the rational first Chern class of `O(D)`. -/
theorem divisor_gysin_unit_eq_firstChernClass (Y : Over (Spec (CommRingCat.of ℂ))) (c n : ℕ)
    (hn : n = c + 1) [SmoothOfRelativeDimension n Y.hom] (I : Y.left.IdealSheafData)
    (hI : I.IsEffectiveCartier)
    [SmoothOfRelativeDimension c (Over.mk (I.subschemeι ≫ Y.hom)).hom]
    [T2Space (ComplexPoint Y)] [CompactSpace (ComplexPoint Y)]
    [SecondCountableTopology (ComplexPoint Y)]
    [T2Space (ComplexPoint (Over.mk (I.subschemeι ≫ Y.hom)))]
    [CompactSpace (ComplexPoint (Over.mk (I.subschemeι ≫ Y.hom)))] :
    letI := (complexChartTauOrientation c
      (ComplexPoint (Over.mk (I.subschemeι ≫ Y.hom)))).choose
    letI := (complexChartTauOrientation n (ComplexPoint Y)).choose
    complexOrientedGysinPushforwardNat ℚ (2 * c) (2 * n)
        (ComplexPoint (Over.mk (I.subschemeι ≫ Y.hom))) (ComplexPoint Y)
        (complexChartTauOrientation c
          (ComplexPoint (Over.mk (I.subschemeι ≫ Y.hom)))).choose_spec.choose
        (complexChartTauOrientation n (ComplexPoint Y)).choose_spec.choose
        (TopCat.ofHom (Point.continuousMap
          (Over.homMk I.subschemeι rfl : Over.mk (I.subschemeι ≫ Y.hom) ⟶ Y))) 0 2 (by omega)
        (cohomologyUnitZero ℚ
          (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ Y.hom))))) =
      integralToRationalCohomology (TopCat.of (ComplexPoint Y)) 2
        (algebraicLineBundleFirstChernClass Y n hI.toInvertibleSheaf.dual) := by
  subst hn
  let j : Over.mk (I.subschemeι ≫ Y.hom) ⟶ Y := Over.homMk I.subschemeι rfl
  have _ : IsClosedImmersion j.left := by
    change IsClosedImmersion I.subschemeι
    infer_instance
  have _ : SmoothOfRelativeDimension c (I.subschemeι ≫ Y.hom) :=
    inferInstanceAs (SmoothOfRelativeDimension c (Over.mk (I.subschemeι ≫ Y.hom)).hom)
  obtain ⟨-, s, -, hs, -, hzero, hreg⟩ := exists_divisorSection Y (c + 1) c I hI
  let Z := generalAnalyticLineBundle Y hI.toInvertibleSheaf.dual
  have _ : Z.IsContMDiff 𝓘(ℂ, Fin (c + 1) → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y hI.toInvertibleSheaf.dual).1 (c + 1)
  let _ : ∀ x : ComplexPoint Y, Module ℝ (Z.Fiber x) := fun _ ↦ inferInstanceAs (Module ℝ ℂ)
  have _ : ∀ x : ComplexPoint Y, IsScalarTower ℝ ℂ (Z.Fiber x) :=
    fun _ ↦ inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
  have _ : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
  have hf := closedImmersion_complexPoint_isSmoothEmbedding j (c + 1) c
  let _ := (complexChartTauOrientation c
    (ComplexPoint (Over.mk (I.subschemeι ≫ Y.hom)))).choose
  let _ := (complexChartTauOrientation (c + 1) (ComplexPoint Y)).choose
  have h := gysin_one_eq_firstChernClass_of_section c
    (ComplexPoint (Over.mk (I.subschemeι ≫ Y.hom))) (ComplexPoint Y) Z.Fiber (Point.map j) hf
    s hs hzero hreg
  refine complexOrientedGysinPushforwardNat_unit_eq_of_complex (2 * c) (2 * (c + 1)) _ _ _ _ _ 2
    (by omega) _ (h.trans ?_)
  exact congrArg (complexIntegralClass (TopCat.of (ComplexPoint Y)) 2)
    (algebraicLineBundleFirstChernClass_eq_integralFirstChernClass Y (c + 1)
      hI.toInvertibleSheaf.dual).symm

end HodgeAtoms
