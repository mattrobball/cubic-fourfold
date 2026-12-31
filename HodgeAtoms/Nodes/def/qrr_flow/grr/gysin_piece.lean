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

/-- Comparison for a test class pushed forward from a clopen piece lying
over an ambient chart of constant dimension. -/
@[blueprint "HodgeAtoms.Stack.refinedGysin_scheme_on_piece"]
theorem refinedGysin_scheme_on_piece
    {P : Over S₀} [LocallyOfFiniteType P.hom] {Y Z : Scheme.{0}}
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
    {U V : Scheme.{0}} (a : U ⟶ P.left) [IsProper a] [Flat a] (n : ℕ)
    [hs : SmoothOfRelativeDimension n (a ≫ P.hom)]
    (b : V ⟶ Y) [AlgebraicGeometry.IsClosedImmersion b] [Flat b]
    (t : V ⟶ U) [LocallyOfFiniteType t] (ht : b ≫ k = t ≫ a)
    (m : ℤ) (x : Stacks.Chow.chowGroup C₀ (t ≫ a ≫ P.hom) m) :
    let y := Stacks.Chow.properChowPushforward C₀ (t ≫ a ≫ P.hom) (k ≫ P.hom) b
      (by rw [← Category.assoc, ht, Category.assoc]) m (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _) x
    chowProperPushforward ℂ (m-r) hD hT d pd
      (schemeRationalChow (Over.mk (pullback.fst i k ≫ i ≫ P.hom)) (m-r) ((1 : ℚ) ⊗ₜ[ℤ]
        (Stacks.Chow.regularNormalGysinClass C₀ (i ≫ P.hom) P.hom i rfl hr).cap k m y)) =
    refinedGysin hZ hP hW f (schemeOverStackMap (Over.homMk k rfl : Over.mk (k ≫ P.hom) ⟶ P)) r hi m
      (schemeRationalChow (Over.mk (k ≫ P.hom)) m ((1 : ℚ) ⊗ₜ[ℤ] y)) := by
  intro y
  let j := pullback.snd i a
  let u := pullback.fst i a
  have sq : IsPullback u j i a := IsPullback.of_hasPullback i a
  have : AlgebraicGeometry.IsClosedImmersion j := inferInstanceAs (AlgebraicGeometry.IsClosedImmersion (pullback.snd i a))
  have hr' := IsRegularClosedImmersionOfCodim.of_isPullback sq hr
  let X' := Over.mk (a ≫ P.hom)
  let Y' := Over.mk (t ≫ a ≫ P.hom)
  let Z' := Over.mk (j ≫ a ≫ P.hom)
  let E := Over.mk (pullback.fst j t ≫ j ≫ a ≫ P.hom)
  let W := Over.mk (k ≫ P.hom)
  let D := Over.mk (pullback.fst i k ≫ i ≫ P.hom)
  let A := Over.mk (i ≫ P.hom)
  let p : Y' ⟶ W := Over.homMk b (by
    change b ≫ k ≫ P.hom = t ≫ a ≫ P.hom
    rw [← Category.assoc, ht, Category.assoc])
  let v : X' ⟶ P := Over.homMk a rfl
  let w : Z' ⟶ A := Over.homMk u (by
    change u ≫ i ≫ P.hom = j ≫ a ≫ P.hom
    rw [← Category.assoc, sq.w, Category.assoc])
  let g : W ⟶ P := Over.homMk k rfl
  let g' : Y' ⟶ X' := Over.homMk t rfl
  let f' : Z' ⟶ X' := Over.homMk j rfl
  have : IsProper p.left := inferInstanceAs (IsProper b)
  have : LocallyOfFiniteType X'.hom := inferInstanceAs (LocallyOfFiniteType (a ≫ P.hom))
  have : LocallyOfFiniteType Y'.hom := inferInstanceAs (LocallyOfFiniteType (t ≫ a ≫ P.hom))
  have : LocallyOfFiniteType E.hom := inferInstanceAs (LocallyOfFiniteType (pullback.fst j t ≫ j ≫ a ≫ P.hom))
  have : SmoothOfRelativeDimension n X'.hom := hs
  have hX' := schemeStack_dm_comp (Q := X') hP a rfl
  have hY' := schemeStack_dm_comp (Q := Y') hW p.left (Over.w p)
  have hZ' := schemeStack_dm_comp (Q := Z') hX' j rfl
  have hsq : IsTwoCartesian (schemeOverStackMap w).left (schemeOverStackMap f').left f.left
      (schemeOverStackMap v).left := by
    rw [schemeOverStackMap_left, schemeOverStackMap_left, hf, schemeOverStackMap_left]
    exact schemePullbackIsTwoCartesian sq
  have hv : IsFlatMorphismDMStacks (schemeOverStackMap v).left := by
    rw [schemeOverStackMap_left]
    exact schemeStackMap_isFlatMorphismDMStacks (φ := a)
  have hpf : IsFlatMorphismDMStacks (schemeOverStackMap p).left := by
    rw [schemeOverStackMap_left]
    exact schemeStackMap_isFlatMorphismDMStacks (φ := b)
  have hp := isProperMorphismDMStacks_of_isClosedImmersion hY' hW (schemeOverStackMap p)
    (by rw [schemeOverStackMap_left]; exact schemeStackMap_isClosedImmersion b)
  have hi' := regularClosedImmersion_flat_square hP.1 hX' f hi (schemeOverStackMap v) hv
    (schemeOverStackMap f').left (by rw [schemeOverStackMap_left]; exact schemeStackMap_isClosedImmersion j)
    (schemeOverStackMap w).left hsq
  have hR := twoFibreProduct_dmFiniteType hZ' hX' hY' (schemeOverStackMap f') (schemeOverStackMap g')
  obtain ⟨hE,e,he,pe,eb,ec⟩ := schemeGysin_presentation (P := X') t j hY'
    (schemeOverStackMap f') (schemeOverStackMap_left f') (schemeOverStackMap g') (schemeOverStackMap_left g') hR
  have : LocallyOfFiniteType (Over.mk (pullback.fst j t ≫ j ≫ X'.hom)).hom := locallyOfFiniteType_of_schemeOverStack hE
  have : LocallyOfFiniteType (Over.mk (t ≫ X'.hom)).hom := locallyOfFiniteType_of_schemeOverStack hY'
  obtain ⟨l,pl,lb,lc,hl⟩ := refinedGysin_scheme_chart_push hZ hP hZ' hX' hW hY' f (schemeOverStackMap f')
    (schemeOverStackMap g) (schemeOverStackMap g') r (schemeOverStackMap p) (schemeOverStackMap v)
    (schemeOverStackMap w) hv hsq (by
      simp only [schemeOverStackMap_left, ← schemeStackMap_comp_eq]
      exact congrArg schemeStackMap ht.symm) hi hi' hp hpf hD hE hT hR d e hd he pd pe
    (pullback.snd i k) (pullback.fst i k) (pullback.snd j t ≫ b) (pullback.fst j t ≫ u) hb hc
    (by rw [eb, schemeOverStackMap_left, ← schemeStackMap_comp_eq]; rfl)
    (by rw [ec, schemeOverStackMap_left, ← schemeStackMap_comp_eq]; rfl)
  have sl : IsPullback (pullback.snd j t) l.left b (pullback.snd i k) := by
    apply IsPullback.of_bot _ lb.symm (IsPullback.of_hasPullback i k).flip
    rw [lc, ht]
    exact (Stacks.Chow.isPullback_subschemeTestBaseChange i j u a sq.flip t).flip
  have hcap := regularCap_proper_flat C₀ P.hom i hr k a j hr' u sq.flip b t ht l.left sl lc m x
  let z := (1 : ℚ) ⊗ₜ[ℤ] x
  have hx := refinedGysin_scheme_smooth_pure (P := X') t j hX' hY' n hZ' (schemeOverStackMap f')
    (schemeOverStackMap_left f') r hi' hr' e he hE hR pe eb m (schemeRationalChow Y' m z)
  erw [LinearEquiv.symm_apply_apply] at hx
  have h := hl m _ _ hx
  erw [schemeRationalChow_push Y' W p m hY' hW hp] at h
  unfold z at h
  simp only [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap] at h
  unfold y
  rw [hcap]
  exact h
end HodgeAtoms.Stack
