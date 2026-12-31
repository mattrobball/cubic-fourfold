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

theorem exceptionalDivisor_isIntegral
    (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left]
    [IsProjective V.hom] [Smooth V.hom] [SmoothOfRelativeDimension 4 V.hom]
    (C : V.left.IdealSheafData) (r : ℕ)
    [AlgebraicGeometry.IsIntegral C.subscheme]
    [SmoothOfRelativeDimension (4 - r) (C.subschemeι ≫ V.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ 4) :
    AlgebraicGeometry.IsIntegral C.exceptionalDivisor.subscheme := by
  haveI : IrreducibleSpace V.left :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced V.left).mp inferInstance).1
  haveI : ConnectedSpace V.left := inferInstance
  haveI : IrreducibleSpace C.subscheme :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced C.subscheme).mp inferInstance).1
  have hproper : ¬ IsIso C.subschemeι := by
    intro hIso
    haveI := hIso
    have hkrull1 : topologicalKrullDim V.left = ((4 : ℕ) : WithBot ℕ∞) := by
      rw [topologicalKrullDim_eq_krullDim]
      exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := V.hom) (d := 4)
    have hkrull2 : topologicalKrullDim C.subscheme = (((4 - r : ℕ)) : WithBot ℕ∞) := by
      rw [topologicalKrullDim_eq_krullDim]
      exact SmoothOfRelativeDimension.orderKrullDim_eq_complex
        (f := C.subschemeι ≫ V.hom) (d := 4 - r)
    have hhomeo : IsHomeomorph (TopCat.homeoOfIso (asIso C.subschemeι.base)) :=
      (TopCat.homeoOfIso (asIso C.subschemeι.base)).isHomeomorph
    have hEq := IsHomeomorph.topologicalKrullDim_eq _ hhomeo
    rw [hkrull1, hkrull2] at hEq
    have hnr : 4 - r = 4 := by exact_mod_cast hEq
    omega
  have hIne : C ≠ ⊥ := by
    intro hC
    apply hproper
    rw [hC]
    infer_instance
  let Xb : AlgebraicGeometry.SmoothProjectiveComplexVariety := ⟨V.left, V.hom⟩
  have hXdim : topologicalKrullDim V.left = (4 : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_krullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := V.hom) (d := 4)
  have hZdim : topologicalKrullDim C.subscheme = ((4 - r : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_krullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex
      (f := C.subschemeι ≫ V.hom) (d := 4 - r)
  haveI : FiniteType V.hom := by
    haveI : LocallyOfFiniteType V.hom := inferInstance
    infer_instance
  exact (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral
    Xb 4 r hXdim C hZdim hr hrn hIne).2

end HodgeAtoms
