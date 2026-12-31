module

import StacksFrontier.AlgebraicGeometry.Chow.FamilyFibreDivisors.FibreDeltaDimension
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinFundamentalClass
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Vanishing
import HodgeAtoms.Nodes.def.chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.def.chow.stack_deformation_space_exists.vcomp_assoc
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


import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.comparisons
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push

import HodgeAtoms.Nodes.def.chow.bivariant_cap.unique
import HodgeAtoms.Nodes.def.chow.bivariant_cap.fundamental
import HodgeAtoms.Nodes.def.chow.bivariant_cap.presentation_square
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_point_free.stack_chart_tools
import HodgeAtoms.Nodes.def.qrr_flow.grr.cap_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.def.chow.bivariant_cap.refined_gysin
import HodgeAtoms.Nodes.def.chow.bivariant_cap.cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.gysin_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.gysin_fundamental_push
public import HodgeAtoms.Nodes.def.qrr_flow.grr.regular_cap
import HodgeAtoms.Nodes.def.qrr_flow.grr.cap_regular
import HodgeAtoms.Nodes.def.qrr_flow.grr.cap_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_cap_chow
import HodgeAtoms.Nodes.def.qrr_flow.grr.scheme_pure
import HodgeAtoms.Nodes.def.qrr_flow.grr.regular_centre
import HodgeAtoms.Nodes.def.qrr_flow.grr.scheme_top_pure
import HodgeAtoms.Nodes.def.qrr_flow.grr.character_dimension.scheme_dimension
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.etale_chart_regular_immersion
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceGeometry
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RiemannRochZeroScheme
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import HodgeAtoms.Nodes.def.qrr_flow.grr.gysin_presentation
import HodgeAtoms.Nodes.def.qrr_flow.grr.gysin_chart_push
import HodgeAtoms.Nodes.def.qrr_flow.grr.scheme_smooth_pure
import HodgeAtoms.Nodes.def.qrr_flow.grr.regular_square
import HodgeAtoms.Nodes.def.qrr_flow.grr.cap_proper_flat
import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.def.chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import StacksFrontier.AlgebraicGeometry.RegularImmersion.CodimLocal
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleClassBaseChange
import HodgeAtoms.Nodes.def.qrr_flow.grr.gysin_piece
import HodgeAtoms.Nodes.def.qrr_flow.grr.chow_pieces
import StacksFrontier.AlgebraicGeometry.AmpleLocallyClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ
open Stacks.AlgebraicGeometry.RegularIdealSheaf

/-- On any scheme test over a smooth scheme, stack refined Gysin is the
cap with the scheme normal class under the rational Chow comparison. -/
@[blueprint "HodgeAtoms.Stack.refinedGysin_scheme_smooth"]
theorem refinedGysin_scheme_smooth
    {P : Over S₀} [LocallyOfFiniteType P.hom] [Smooth P.hom] {Y Z : Scheme.{0}}
    (k : Y ⟶ P.left) [LocallyOfFiniteType k] (i : Z ⟶ P.left) [AlgebraicGeometry.IsClosedImmersion i] [LocallyOfFiniteType i]
    [LocallyOfFiniteType (Over.mk (k ≫ P.hom)).hom] [LocallyOfFiniteType (Over.mk (pullback.fst i k ≫ i ≫ P.hom)).hom]
    (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (hW : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (k ≫ P.hom))))
    (hZ : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (i ≫ P.hom))))
    (f : StackOver.Hom (schemeOverStack (Over.mk (i ≫ P.hom))) (schemeOverStack P))
    (hf : f.left = schemeStackMap i) (r : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension r f.left)
    (hr : IsRegularClosedImmersionOfCodim i r)
    (d : StackOver.Hom (schemeOverStack (Over.mk (pullback.fst i k ≫ i ≫ P.hom))) (StackOver.twoFibreProduct (schemeOverStackMap (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P)) f))
    (hd : d.left.IsFiberwiseEquiv)
    (hD : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (pullback.fst i k ≫ i ≫ P.hom))))
    (hT : IsSeparatedDMFiniteType (StackOver.twoFibreProduct (schemeOverStackMap (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P)) f))
    (pd : IsProperMorphismDMStacks hD hT d)
    (hb : d.left.vcomp (StackOver.twoFibreProductFst (schemeOverStackMap (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P)) f).left =
      schemeStackMap (pullback.snd i k))
    (hc : d.left.vcomp (StackOver.twoFibreProductSnd
      (schemeOverStackMap (Over.homMk k rfl : Over.mk (k ≫ P.hom) ⟶ P)) f).left =
      schemeStackMap (pullback.fst i k))
    (m : ℤ) (z : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ (k ≫ P.hom) m) :
    chowProperPushforward ℂ (m-r) hD hT d pd
      (schemeRationalChow (Over.mk (pullback.fst i k ≫ i ≫ P.hom)) (m-r)
        (((Stacks.Chow.regularNormalGysinClass C₀ (i ≫ P.hom) P.hom i rfl hr).cap k m).toIntLinearMap.baseChange ℚ z)) =
    refinedGysin hZ hP hW f (schemeOverStackMap (Over.homMk k rfl : Over.mk (k ≫ P.hom) ⟶ P)) r hi m
      (schemeRationalChow (Over.mk (k ≫ P.hom)) m z) := by
  have hq : QuasiCompact (k ≫ P.hom) :=
    schemeStack_quasiCompact_of_isFiniteTypeStack (Over.mk (k ≫ P.hom)) hW.2.2
  have : CompactSpace Y := Stacks.AmpleLocallyClosed.compactSpace_of_quasiCompact (k ≫ P.hom) hq inferInstance
  let L := (chowProperPushforward ℂ (m-r) hD hT d pd).comp
    ((schemeRationalChow (Over.mk (pullback.fst i k ≫ i ≫ P.hom)) (m-r)).toLinearMap.comp
      (((Stacks.Chow.regularNormalGysinClass C₀ (i ≫ P.hom) P.hom i rfl hr).cap k m).toIntLinearMap.baseChange ℚ))
  let R := (refinedGysin hZ hP hW f (schemeOverStackMap (Over.homMk k rfl : Over.mk (k ≫ P.hom) ⟶ P))
    r hi m).comp (schemeRationalChow (Over.mk (k ≫ P.hom)) m).toLinearMap
  refine DFunLike.congr_fun (rationalChow_ext_on_pieces P.hom k m L R ?_) z
  intro U V a ha hfa n hs b hcb hfb t hft ht x y
  dsimp only [L, R, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  erw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap]
  exact refinedGysin_scheme_on_piece k i hP hW hZ f hf r hi hr d hd hD hT pd hb hc a n b t ht m x
end HodgeAtoms.Stack
