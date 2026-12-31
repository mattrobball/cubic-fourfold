module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_algebraic
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_classes_pullback
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_step_lof_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing.cup_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_one_gradedMonoid_mk
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeConjecture.Mathlib.Topology.KrullDimension
import Hironaka.Scheme.FiniteType
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Integral
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import Mathlib.Algebra.Module.ULift

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open AlgebraicTopology.Singular
open scoped DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

theorem gysinPushforwardNat_cap_eq
    (D B : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral D.left] [IsProjective D.hom] [SmoothOfRelativeDimension 3 D.hom]
    [AlgebraicGeometry.IsIntegral B.left] [IsProjective B.hom] [SmoothOfRelativeDimension 4 B.hom]
    (j : D ⟶ B) (y : Cohomology ℚ (TopCat.of (ComplexPoint D)) 2) :
    let oriD := complexChartTauOrientation 3 (ComplexPoint D)
    letI : ChartedSpace (Fin 6 → ℝ) (ComplexPoint D) := oriD.choose
    let oD := oriD.choose_spec.choose
    let oriB := complexChartTauOrientation 4 (ComplexPoint B)
    letI : ChartedSpace (Fin 8 → ℝ) (ComplexPoint B) := oriB.choose
    let oB := oriB.choose_spec.choose
    complexPointRationalCap B 4 2 (by decide)
      ((cochainModelComparison ℚ (TopCat.of (ComplexPoint B)) 4).hom.hom
        (complexOrientedGysinPushforwardNat ℚ 6 8 (ComplexPoint D) (ComplexPoint B)
          oD oB (complexAnalytification.map j) 2 4 rfl y)) =
    homologyMap ℚ 4 (complexAnalytification.map j)
      (complexPointRationalCap D 3 2 (by decide)
        ((cochainModelComparison ℚ (TopCat.of (ComplexPoint D)) 2).hom.hom y)) := by
  intro oriD oD oriB oB
  letI : ChartedSpace (Fin 6 → ℝ) (ComplexPoint D) := oriD.choose
  letI : ChartedSpace (Fin 8 → ℝ) (ComplexPoint B) := oriB.choose
  let TD := TopCat.of (ComplexPoint D)
  let TB := TopCat.of (ComplexPoint B)
  let gysin := complexOrientedGysinPushforwardNat ℚ 6 8 (ComplexPoint D) (ComplexPoint B)
    oD oB (complexAnalytification.map j) 2 4 rfl y
  have hBcap : complexPointRationalCap B 4 2 (by decide)
      ((cochainModelComparison ℚ TB 4).hom.hom gysin) =
      capFundamentalClass ℚ 8 (ComplexPoint B) oB 4 4 (by decide) gysin := by
    rw [complexPointRationalCap_eq]
    have hcancel : (cochainModelComparison ℚ TB 4).symm.toLinearEquiv.toLinearMap
        ((cochainModelComparison ℚ TB 4).hom.hom gysin) = gysin := by
      rw [← CategoryTheory.Iso.toLinearEquiv_symm,
        ← CategoryTheory.Iso.toLinearEquiv_apply (cochainModelComparison ℚ TB 4)]
      exact LinearEquiv.symm_apply_apply _ _
    show capFundamentalClass ℚ 8 (ComplexPoint B) oB 4 4 (by decide)
      ((cochainModelComparison ℚ TB 4).symm.toLinearEquiv.toLinearMap
        ((cochainModelComparison ℚ TB 4).hom.hom gysin)) = _
    rw [hcancel]
  have hDcap : complexPointRationalCap D 3 2 (by decide)
      ((cochainModelComparison ℚ TD 2).hom.hom y) =
      capFundamentalClass ℚ 6 (ComplexPoint D) oD 2 4 (by decide) y := by
    rw [complexPointRationalCap_eq]
    have hcancel : (cochainModelComparison ℚ TD 2).symm.toLinearEquiv.toLinearMap
        ((cochainModelComparison ℚ TD 2).hom.hom y) = y := by
      rw [← CategoryTheory.Iso.toLinearEquiv_symm,
        ← CategoryTheory.Iso.toLinearEquiv_apply (cochainModelComparison ℚ TD 2)]
      exact LinearEquiv.symm_apply_apply _ _
    show capFundamentalClass ℚ 6 (ComplexPoint D) oD 2 4 (by decide)
      ((cochainModelComparison ℚ TD 2).symm.toLinearEquiv.toLinearMap
        ((cochainModelComparison ℚ TD 2).hom.hom y)) = _
    rw [hcancel]
  rw [hBcap, hDcap]
  have hgys := complexOrientedGysinPushforwardNat_cap
    (R := ℚ) (nD := 6) (nZ := 8) (D := ComplexPoint D) (Z := ComplexPoint B)
    (oD := oD) (oZ := oB) (pi := complexAnalytification.map j)
    (m := 2) (t := 4) (hshift := rfl) (hm := by decide) (α := y)
  exact hgys

end HodgeAtoms
