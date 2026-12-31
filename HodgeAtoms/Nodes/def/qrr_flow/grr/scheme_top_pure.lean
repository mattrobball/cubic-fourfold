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
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.diagonal_infra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_base_key
import StacksFrontier.AlgebraicGeometry.Chow.DiagonalVirtualNormalBundle
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinFundamentalClass
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Restriction
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.RankZero
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.iso_test
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.smooth_cap

public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Vanishing
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.IteratedChernCap
import HodgeAtoms.Nodes.Concepts.smooth_closed_substack_isIso_of_surjective_points.isIso_of_forall
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle_exists_unique
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.fundamental_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.RationalPointIndivisibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme.compare

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.fundamental

public section
open TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ

/-- The two fundamental classes agree on a pure-dimensional scheme over the field. -/
@[blueprint "HodgeAtoms.Stack.schemeRationalChow_top_pure"]
theorem schemeRationalChow_top_pure (P : Over S₀) [LocallyOfFiniteType P.hom]
    (hP : IsSeparatedDMFiniteType (schemeOverStack P)) (n : ℕ)
    [Flat P.hom] [PureRelativeDimension n P.hom]
    (hd : Stacks.AlgebraicGeometry.RelativeDimension P.hom n) :
    schemeRationalChow P (0 + (n : ℤ))
      ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ P.hom (0 + (n : ℤ))) =
      closedSubstackFundamentalChowClass (schemeOverStack P) hP
        (ClosedSubstack.top (schemeOverStack P).X) (0 + (n : ℤ)) := by
  apply (schemeRationalChow P (0 + (n : ℤ))).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  symm
  let B : Over S₀ := Over.mk (𝟙 S₀ ≫ 𝟙 S₀)
  have : IsIso B.hom := inferInstanceAs (IsIso (𝟙 S₀ ≫ 𝟙 S₀))
  have hB := schemeStackSeparatedDMFiniteType B
  let q : P ⟶ B := Over.homMk P.hom (by simp [B])
  let g := schemeOverStackMap q
  have : Flat q.left := inferInstanceAs (Flat P.hom)
  have : LocallyOfFiniteType q.left := inferInstanceAs (LocallyOfFiniteType P.hom)
  have : PureRelativeDimension n q.left := inferInstanceAs (PureRelativeDimension n P.hom)
  have hrel : Stacks.AlgebraicGeometry.RelativeDimension q.left n := hd
  have flat : IsFlatMorphismDMStacks g.left := by
    rw [show g.left = schemeStackMap q.left from schemeOverStackMap_left q]
    exact schemeStackMap_isFlatMorphismDMStacks
  have pure : IsPureRelativeDimensionDMStacks g.left n := by
    rw [show g.left = schemeStackMap q.left from schemeOverStackMap_left q]
    exact schemeStackMap_isPureRelativeDimensionDMStacks
  let : P.left.Over S₀ := ⟨P.hom⟩
  let : B.left.Over S₀ := ⟨B.hom⟩
  have : LocallyOfFiniteType (P.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType P.hom)
  have : LocallyOfFiniteType (B.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType B.hom)
  have := LocallyOfFiniteType.isLocallyNoetherian P.hom
  have := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have : AlgebraicGeometry.IsIntegral B.left := inferInstanceAs (AlgebraicGeometry.IsIntegral S₀)
  have dim : topologicalKrullDim B.left = (0 : ℕ) := by
    change topologicalKrullDim S₀ = (0 : ℕ)
    simpa only [Nat.cast_zero] using Stacks.WeilCohomology.topologicalKrullDim_spec_field ℂ
  have top := HodgeAtoms.trrScheme_top B 0 dim hB
  rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at top
  have eq := HodgeAtoms.trrScheme_flat P B q n hrel 0 (0 + (n : ℤ)) rfl hP hB g
    (schemeOverStackMap_left q) flat pure
    (closedSubstackFundamentalChowClass (schemeOverStack B) hB (ClosedSubstack.top _) 0)
  have invtop : (ClosedSubstack.top (schemeOverStack B).X).inverseImage g.left =
      ClosedSubstack.top (schemeOverStack P).X := by
    apply ClosedSubstack.ext
    apply congrArg Pseudofunctor.ObjectProperty.mk
    funext T x
    apply propext
    change ((ClosedSubstack.top (schemeOverStack B).X).inverseImage g.left).objects.prop T x ↔
      (ClosedSubstack.top (schemeOverStack P).X).objects.prop T x
    rw [ClosedSubstack.mem_inverseImage_iff, ClosedSubstack.top_objects_prop, ClosedSubstack.top_objects_prop]
    exact Iff.rfl
  rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass, invtop,
    rationalChowReindex_rfl, top, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    AddMonoidHom.comp_apply, Stacks.Chow.flatPullbackChowOfRelativeDimension_fundamentalChowClass
      C₀ P.hom B.hom q.left (Over.w q) n hrel 0 (Stacks.Chow.schemeDeltaDimension_fieldChowSituation_base ℂ)] at eq
  rw [schemeRationalChow_symm_apply]
  exact eq

end HodgeAtoms.Stack
