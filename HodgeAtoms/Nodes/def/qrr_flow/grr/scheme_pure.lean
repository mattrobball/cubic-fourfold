module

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

/-- Change the degree before or after pushing a scheme class to a stack. -/
theorem schemeRationalChow_push_degree {D : Over S₀} [LocallyOfFiniteType D.hom]
    {T : StackOver S₀} (hD : IsSeparatedDMFiniteType (schemeOverStack D))
    (hT : IsSeparatedDMFiniteType T) (d : StackOver.Hom (schemeOverStack D) T)
    (pd : IsProperMorphismDMStacks hD hT d) {m l : ℤ} (h : m = l)
    (x : Stacks.Chow.chowGroup C₀ D.hom m) :
    chowProperPushforward ℂ l hD hT d pd
      (schemeRationalChow D l ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.chowGroupDegreeEquiv C₀ _ h x)) =
    rationalChowReindex h (chowProperPushforward ℂ m hD hT d pd
      (schemeRationalChow D m ((1 : ℚ) ⊗ₜ[ℤ] x))) := by
  subst l
  rw [rationalChowReindex_rfl]
  rfl

/-- The comparison on a class presented as the cap of a bivariant class. -/
theorem refinedGysin_scheme_of_cap
    {P : Over S₀} [LocallyOfFiniteType P.hom] {Y Z : Scheme.{0}}
    (k : Y ⟶ P.left) [LocallyOfFiniteType k] (i : Z ⟶ P.left) [AlgebraicGeometry.IsClosedImmersion i] [LocallyOfFiniteType i]
    [LocallyOfFiniteType (Over.mk (k ≫ P.hom)).hom] [LocallyOfFiniteType (Over.mk (pullback.fst i k ≫ i ≫ P.hom)).hom]
    (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (hW : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (k ≫ P.hom))))
    (n : ℕ) (hs : SmoothAlgebraicStackOfDimension (schemeOverStack P) n)
    (hn : Stacks.Chow.schemeDeltaDimension C₀ P.hom ≤ ((n : ℤ) : EInt))
    (hZ : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (i ≫ P.hom))))
    (f : StackOver.Hom (schemeOverStack (Over.mk (i ≫ P.hom))) (schemeOverStack P))
    (hf : f.left = schemeStackMap i) (r : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension r f.left)
    (hr : IsRegularClosedImmersionOfCodim i r)
    (hz : letI : LocallyOfFiniteType (Over.mk (i ≫ P.hom)).hom := inferInstanceAs (LocallyOfFiniteType (i ≫ P.hom))
          schemeRationalChow (Over.mk (i ≫ P.hom)) ((n : ℤ)-r)
            ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ (i ≫ P.hom) ((n : ℤ)-r)) =
          closedSubstackFundamentalChowClass _ hZ (ClosedSubstack.top _) ((n : ℤ)-r))
    (d : StackOver.Hom (schemeOverStack (Over.mk (pullback.fst i k ≫ i ≫ P.hom))) (StackOver.twoFibreProduct (schemeOverStackMap (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P)) f))
    (hd : d.left.IsFiberwiseEquiv)
    (hD : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (pullback.fst i k ≫ i ≫ P.hom))))
    (hT : IsSeparatedDMFiniteType (StackOver.twoFibreProduct (schemeOverStackMap (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P)) f))
    (pd : IsProperMorphismDMStacks hD hT d)
    (hb : d.left.vcomp (StackOver.twoFibreProductFst (schemeOverStackMap (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P)) f).left =
      schemeStackMap (pullback.snd i k))
    (m : ℤ) (y : rationalChowGroup (schemeOverStack (Over.mk (k ≫ P.hom))).X m)
    {p : ℤ} (c : Stacks.Chow.BivariantClass C₀ G₀ (k ≫ P.hom) P.hom k rfl p)
    (hm : (n : ℤ) - p = m)
    (h : letI : LocallyOfFiniteType (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P).left := inferInstanceAs (LocallyOfFiniteType k)
         IsBivariantCap (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P) c (𝟙 (schemeOverStack P).toOver) (schemeOverStackMap (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P))
      (𝟙 (schemeOverStack (Over.mk (k ≫ P.hom))).toOver) (closedSubstackFundamentalChowClass (schemeOverStack P) hP (ClosedSubstack.top _) (n : ℤ)) y) :
    chowProperPushforward ℂ (m-r) hD hT d pd
      (schemeRationalChow (Over.mk (pullback.fst i k ≫ i ≫ P.hom)) (m-r) (((Stacks.Chow.regularNormalGysinClass C₀ (i ≫ P.hom) P.hom i rfl hr).cap k m).toIntLinearMap.baseChange ℚ
        ((schemeRationalChow (Over.mk (k ≫ P.hom)) m).symm y))) =
    refinedGysin hZ hP hW f (schemeOverStackMap (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P)) r hi m y := by
  subst m
  have : LocallyOfFiniteType (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P).left := inferInstanceAs (LocallyOfFiniteType k)
  have hunit := bivariantFundamental_identity hP hW h
    (schemeRationalChow_fundamental P hP n hs (closedSubstackFundamentalChowClass (schemeOverStack P) hP (ClosedSubstack.top _) (n : ℤ)) (isFundamentalRationalClass_top _ hP _))
  have hcomm := regularCap_commute_fundamental C₀ P.hom i k hr c n hn
  have he := bivariantFundamental_regular hP hW (by omega : (0 : ℤ) ≤ n) hs.2.2 h rfl i hZ f hf r hi hz
    d hd hD hT pd (pullbackSymmetry k i).hom (by
      change _ ≫ pullback.fst i k ≫ i ≫ P.hom = pullback.fst k i ≫ k ≫ P.hom
      simp [pullback.condition_assoc]) (by
      rw [hb, ← schemeStackMap_comp_eq, pullbackSymmetry_hom_comp_snd]
      rfl)
  rw [← hunit, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap]
  refine Eq.trans (congrArg (fun z : Stacks.Chow.chowGroup C₀ (pullback.fst i k ≫ i ≫ P.hom) ((n : ℤ)-p-r) => chowProperPushforward ℂ ((n : ℤ)-p-r) hD hT d pd
    (schemeRationalChow (Over.mk (pullback.fst i k ≫ i ≫ P.hom)) ((n : ℤ)-p-r) ((1 : ℚ) ⊗ₜ[ℤ] z))) hcomm) ?_
  refine (schemeRationalChow_push_degree hD hT d pd (by omega : (n : ℤ) - r - p = n - p - r) _).trans ?_
  rw [hunit]
  exact he

/-- Comparison of refined Gysin with the normal bivariant class, on a smooth
ambient scheme of pure dimension with compatible fundamental classes. -/
@[blueprint "HodgeAtoms.Stack.refinedGysin_scheme_pure"]
theorem refinedGysin_scheme_pure
    {P : Over S₀} [LocallyOfFiniteType P.hom] {Y Z : Scheme.{0}}
    (k : Y ⟶ P.left) [LocallyOfFiniteType k] (i : Z ⟶ P.left) [AlgebraicGeometry.IsClosedImmersion i] [LocallyOfFiniteType i]
    [LocallyOfFiniteType (Over.mk (k ≫ P.hom)).hom] [LocallyOfFiniteType (Over.mk (pullback.fst i k ≫ i ≫ P.hom)).hom]
    (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (hW : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (k ≫ P.hom))))
    (n : ℕ) (hs : SmoothAlgebraicStackOfDimension (schemeOverStack P) n)
    (hn : Stacks.Chow.schemeDeltaDimension C₀ P.hom ≤ ((n : ℤ) : EInt))
    (hZ : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (i ≫ P.hom))))
    (f : StackOver.Hom (schemeOverStack (Over.mk (i ≫ P.hom))) (schemeOverStack P))
    (hf : f.left = schemeStackMap i) (r : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension r f.left)
    (hr : IsRegularClosedImmersionOfCodim i r)
    (hz : letI : LocallyOfFiniteType (Over.mk (i ≫ P.hom)).hom := inferInstanceAs (LocallyOfFiniteType (i ≫ P.hom))
          schemeRationalChow (Over.mk (i ≫ P.hom)) ((n : ℤ)-r)
            ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ (i ≫ P.hom) ((n : ℤ)-r)) =
          closedSubstackFundamentalChowClass _ hZ (ClosedSubstack.top _) ((n : ℤ)-r))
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
  have : LocallyOfFiniteType (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P).left := inferInstanceAs (LocallyOfFiniteType k)
  obtain ⟨N,hN,c,h⟩ := exists_isBivariantCap_fundamental (Over.homMk k rfl : (Over.mk (k ≫ P.hom)) ⟶ P) hP hW hs (closedSubstackFundamentalChowClass (schemeOverStack P) hP (ClosedSubstack.top _) (n : ℤ))
    (isFundamentalRationalClass_top _ hP _) m y
  have e := refinedGysin_scheme_of_cap k i hP hW n hs hn hZ f hf r hi hr hz d hd hD hT pd hb
    m (N • y) c (by omega) h
  simp only [map_nsmul] at e
  apply smul_right_injective _ (by exact_mod_cast hN : (N : ℚ) ≠ 0)
  simpa only [Nat.cast_smul_eq_nsmul] using e
end HodgeAtoms.Stack
