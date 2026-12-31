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

/-- Fundamental classes of a regular centre agree, including when the centre is empty. -/
theorem schemeRationalChow_regularCentre {P : Over S₀} [LocallyOfFiniteType P.hom] {Z : Scheme.{0}}
    (i : Z ⟶ P.left) [AlgebraicGeometry.IsClosedImmersion i] [LocallyOfFiniteType i]
    (n : ℕ) [SmoothOfRelativeDimension n P.hom]
    (hZ : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (i ≫ P.hom))))
    (f : StackOver.Hom (schemeOverStack (Over.mk (i ≫ P.hom))) (schemeOverStack P))
    (hf : f.left = schemeStackMap i) (r : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension r f.left) :
    letI : LocallyOfFiniteType (Over.mk (i ≫ P.hom)).hom := inferInstanceAs (LocallyOfFiniteType (i ≫ P.hom))
    schemeRationalChow (Over.mk (i ≫ P.hom)) ((n : ℤ)-r)
      ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ (i ≫ P.hom) ((n : ℤ)-r)) =
      closedSubstackFundamentalChowClass _ hZ (ClosedSubstack.top _) ((n : ℤ)-r) := by
  let B : Over S₀ := Over.mk (i ≫ P.hom)
  have : LocallyOfFiniteType B.hom := inferInstanceAs (LocallyOfFiniteType (i ≫ P.hom))
  rcases isEmpty_or_nonempty Z with he|hne
  · have : IsEmpty B.left := he
    have := Stacks.Chow.subsingleton_chowGroup_of_isEmpty C₀ B.hom ((n : ℤ)-r)
    apply (schemeRationalChow B ((n : ℤ)-r)).symm.injective
    exact Subsingleton.elim _ _
  have sq := isTwoCartesian_swap (isTwoCartesian_identities f)
  have hi' : i.IsRegularImmersion r :=
    isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_etale hi
      (Over.Hom.left (𝟙 (schemeOverStack P).toOver))
      (isRepresentableWith_etale_surjective_of_equiv _ (StackInGroupoids.Hom.isFiberwiseEquiv_id _)).1
      i (Over.Hom.left (𝟙 (schemeOverStack B).toOver)) (by rw [← hf]; exact sq)
  obtain ⟨hp,hd,hle⟩ := regularCentre_pureDimension P.hom (n := n) i hi'
  have : Flat B.hom := Stacks.ProjectiveSpace.flat_of_to_spec_field ℂ B.hom
  have : PureRelativeDimension (n-r) B.hom := hp
  have h := schemeRationalChow_top_pure B hZ (n-r) hd
  rw [zero_add, Nat.cast_sub (hle hne)] at h
  exact h

/-- On every scheme test over a smooth scheme of constant relative dimension,
the stack refined Gysin map is the cap with the scheme normal class. -/
@[blueprint "HodgeAtoms.Stack.refinedGysin_scheme_smooth_pure"]
theorem refinedGysin_scheme_smooth_pure
    {P : Over S₀} [LocallyOfFiniteType P.hom] {Y Z : Scheme.{0}}
    (k : Y ⟶ P.left) [LocallyOfFiniteType k] (i : Z ⟶ P.left) [AlgebraicGeometry.IsClosedImmersion i] [LocallyOfFiniteType i]
    [LocallyOfFiniteType (Over.mk (k ≫ P.hom)).hom] [LocallyOfFiniteType (Over.mk (pullback.fst i k ≫ i ≫ P.hom)).hom]
    (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (hW : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (k ≫ P.hom))))
    (n : ℕ) [hs : SmoothOfRelativeDimension n P.hom]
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
    (m : ℤ) (y : rationalChowGroup (schemeOverStack (Over.mk (k ≫ P.hom))).X m) :
    chowProperPushforward ℂ (m-r) hD hT d pd
      (schemeRationalChow (Over.mk (pullback.fst i k ≫ i ≫ P.hom)) (m-r) (((Stacks.Chow.regularNormalGysinClass C₀ (i ≫ P.hom) P.hom i rfl hr).cap k m).toIntLinearMap.baseChange ℚ
        ((schemeRationalChow (Over.mk (k ≫ P.hom)) m).symm y))) =
    refinedGysin hZ hP hW f (schemeOverStackMap (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P)) r hi m y := by
  have hp := ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hs).2
  have hle := ((pureRelativeDimension_iff_of_field P.hom).mp hp).1
  have hdim := (relativeDimensionLE_iff_of_field P.hom).mp hle
  have hn := Stacks.AlgebraicGeometry.schemeDeltaDimension_fieldChowSituation_le_of_topologicalKrullDim_le
    ℂ P.hom (𝟙 P.left) n hdim
  rw [Stacks.Chow.schemeDeltaDimension_congr C₀ (Category.id_comp P.hom)] at hn
  exact refinedGysin_scheme_pure k i hP hW n (smoothAlgebraicStackOfDimension_schemeOverStack P n)
    hn hZ f hf r hi hr (schemeRationalChow_regularCentre i n hZ f hf r hi) d hd hD hT pd hb m y
end HodgeAtoms.Stack
