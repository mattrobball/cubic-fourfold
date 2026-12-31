module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Composition
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap


import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.pullback_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_refinement
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares

import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.complement_product
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- The open complement of the special fibre has a scheme presentation whenever
the ambient stack does, by taking the product with the punctured affine line. -/
theorem bivariantOpenChart {F Z : StackOver S₀} {w : StackOver.Hom F Z}
    (D : StackDeformationSpace w) (hZ : IsSeparatedDMFiniteType Z)
    (X : Over S₀) (e : StackOver.Hom (schemeOverStack X) Z) (he : e.left.IsFiberwiseEquiv) :
    ∃ (Y : Over S₀) (d : StackOver.Hom (schemeOverStack Y) (D.zero.openComplement D.total).1),
      d.left.IsFiberwiseEquiv := by
  obtain ⟨b, _, hs⟩ := exists_isTwoCartesian_openPart w hZ D
  let G := (𝔸(PUnit.{1}; S₀)).basicOpen (AffineSpace.coord S₀ PUnit.unit)
  let g := G.ι ≫ (𝔸(PUnit.{1}; S₀) ↘ S₀)
  let Y : Over S₀ := Over.mk (pullback.snd g X.hom ≫ X.hom)
  let v : Y ⟶ X := Over.homMk (pullback.snd g X.hom) rfl
  have hea : e.left.vcomp Z.toBase = schemeStackMap X.hom := Over.w e
  have ho : IsTwoCartesian (schemeStackMap (pullback.fst g X.hom)) (schemeOverStackMap v).left
      (schemeStackMap g) (schemeStackMap X.hom) := by
    rw [schemeOverStackMap_left]
    exact HodgeAtoms.isTwoCartesian_of_squareAt
      (HodgeAtoms.nonempty_twoCartesianSquareAt_schemeStackMap (IsPullback.of_hasPullback g X.hom)).some
  obtain ⟨i⟩ := nonempty_iso_of_isTwoCartesian ho
  rw [← hea] at i
  obtain ⟨z, ⟨hb⟩, ⟨hr⟩⟩ := isTwoCartesian_lift_over_scheme (isTwoCartesian_swap hs)
    (V := pullback g X.hom) (schemeStackMap (pullback.fst g X.hom))
    ((schemeOverStackMap v).left.vcomp e.left)
    (i ≪≫ (Pseudofunctor.StrongTrans.associator (schemeOverStackMap v).left e.left Z.toBase).symm)
  obtain ⟨d, hz⟩ := exists_over_hom D.openProjection (schemeOverStackMap v) e z ⟨hr⟩
  refine ⟨Y, d, ?_⟩
  rw [hz]
  have hc := isTwoCartesian_paste_cancel_scheme S₀ (topL := z) (botL := e.left)
    (HodgeAtoms.hom_schemeStack_eq_of_iso hb).symm hea.symm (isTwoCartesian_swap hs) ho hr
  exact isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hc he

end HodgeAtoms.Stack
