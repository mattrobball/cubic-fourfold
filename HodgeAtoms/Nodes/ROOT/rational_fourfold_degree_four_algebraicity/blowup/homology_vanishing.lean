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

theorem singularHomology_eq_zero_of_dim
    (Z : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsReduced Z.left] [IsProjective Z.hom]
    (d : ℕ) [SmoothOfRelativeDimension d Z.hom] [Nonempty Z.left] (n : ℕ) (hn : 2 * d < n)
    (z : Homology ℚ (TopCat.of (ComplexPoint Z)) n) : z = 0 := by
  have hd : topologicalKrullDim Z.left = d :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension Z.hom
  have hZ := HodgeAtoms.projectiveHomologyBound Z d hd n hn
  let e : (ModuleCat.of ℚ (ULift.{0} ℚ)) ≅ (ModuleCat.of ℚ ℚ) :=
    (ULift.moduleEquiv (R := ℚ) (M := ℚ)).toModuleIso
  let S := _root_.AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)
  have hF := S.mapIso e
  have hX := hF.app (TopCat.of (ComplexPoint Z))
  have hH := HomologicalComplex.homologyMapIso hX n
  have hzero : CategoryTheory.Limits.IsZero ((((S.obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of (ComplexPoint Z))).homology n)) :=
    CategoryTheory.Limits.IsZero.of_iso hZ hH.symm
  have hzero' : CategoryTheory.Limits.IsZero (Homology ℚ (TopCat.of (ComplexPoint Z)) n) := hzero
  haveI := ModuleCat.subsingleton_of_isZero hzero'
  exact Subsingleton.elim z 0

end HodgeAtoms
