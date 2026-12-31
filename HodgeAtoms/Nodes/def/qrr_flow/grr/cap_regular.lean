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
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

variable {W P : Over S₀} [LocallyOfFiniteType W.hom] [LocallyOfFiniteType P.hom] {g : W ⟶ P}
    [LocallyOfFiniteType g.left] {p : ℤ}
    {c : Stacks.Chow.BivariantClass C₀ G₀ W.hom P.hom g.left (Over.w g) p}

/-- On a regular centre the refined Gysin image of a cap with the ambient
fundamental class is the cap with the fundamental class of the centre. -/
@[blueprint "HodgeAtoms.Stack.bivariantFundamental_regular"]
theorem bivariantFundamental_regular (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (hW : IsSeparatedDMFiniteType (schemeOverStack W)) {n m : ℤ} (hn : 0 ≤ n)
    (hdim : ∀ x : GeometricPoint (schemeOverStack P).X, HasDimensionAt (schemeOverStack P) x n)
    {y : rationalChowGroup (schemeOverStack W).X m}
    (h : IsBivariantCap g c (𝟙 (schemeOverStack P).toOver) (schemeOverStackMap g)
      (𝟙 (schemeOverStack W).toOver)
      (closedSubstackFundamentalChowClass (schemeOverStack P) hP (ClosedSubstack.top _) n) y)
    (hm : n - p = m)
    {Z : Scheme.{0}} (i : Z ⟶ P.left) [LocallyOfFiniteType i] [Mono i]
    (hZ : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (i ≫ P.hom))))
    (f : StackOver.Hom (schemeOverStack (Over.mk (i ≫ P.hom))) (schemeOverStack P))
    (hf : f.left = schemeStackMap i) (r : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension r f.left)
    (hz : letI : LocallyOfFiniteType (Over.mk (i ≫ P.hom)).hom := inferInstanceAs (LocallyOfFiniteType (i ≫ P.hom))
          schemeRationalChow (Over.mk (i ≫ P.hom)) (n-r)
            ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ (i ≫ P.hom) (n-r)) =
          closedSubstackFundamentalChowClass _ hZ (ClosedSubstack.top _) (n-r))
    {D : Over S₀} [LocallyOfFiniteType D.hom]
    (d : StackOver.Hom (schemeOverStack D) (StackOver.twoFibreProduct (schemeOverStackMap g) f))
    (hd : d.left.IsFiberwiseEquiv)
    (hD : IsSeparatedDMFiniteType (schemeOverStack D))
    (hT' : IsSeparatedDMFiniteType (StackOver.twoFibreProduct (schemeOverStackMap g) f))
    (pd : IsProperMorphismDMStacks hD hT' d)
    (j : pullback g.left i ⟶ D.left) [IsIso j] (hj : j ≫ D.hom = pullback.fst g.left i ≫ W.hom)
    (hb : (schemeStackMap j).vcomp (d.left.vcomp (StackOver.twoFibreProductFst (schemeOverStackMap g) f).left) =
      schemeStackMap (pullback.fst g.left i)) :
    rationalChowReindex (by omega : n - r - p = m - r)
      (chowProperPushforward ℂ (n-r-p) hD hT' d pd
        (schemeRationalChow D (n-r-p) ((1 : ℚ) ⊗ₜ[ℤ]
          Stacks.Chow.chowPushforwardOfIso C₀ _ D.hom j hj (n-r-p)
            (c.cap i (n-r) (Stacks.Chow.fundamentalChowClass C₀ _ (n-r)))))) =
    refinedGysin hZ hP hW f (schemeOverStackMap g) r hi m y := by
  let t := 𝟙 (schemeOverStack P).toOver
  let B : Over S₀ := Over.mk (i ≫ P.hom)
  have : LocallyOfFiniteType B.hom := inferInstanceAs (LocallyOfFiniteType (i ≫ P.hom))
  obtain ⟨q,_,hq⟩ := IsBivariantCap.refinedGysin hZ hP hP hW f r hi t (schemeOverStackMap g)
    (r := schemeOverStackMap g) (Category.comp_id (show (schemeOverStack W).toOver ⟶ (schemeOverStack P).toOver from schemeOverStackMap g)).symm (isTwoCartesian_identities (schemeOverStackMap g))
    P t (StackInGroupoids.Hom.isFiberwiseEquiv_id _) hm h
  obtain ⟨e,he,_,⟨ef⟩⟩ := isTwoCartesian_equiv_twoFibreProduct f t (𝟙 (schemeOverStack B).toOver) f
    (isTwoCartesian_identities f)
  have hT := twoFibreProduct_dmFiniteType hZ hP hP f t
  have pe := (equiv_isProper_flat_pureDimensionZero hZ hT e he).1
  refine bivariantFundamental_eval hq (by omega) i e he ?_ hZ hT pe ?_ d hd hD hT' pd j hj ?_
  · change e.left.vcomp ((StackOver.twoFibreProductFst t f).left.vcomp (Over.Hom.left t)) = _
    exact (congrArg (fun z => e.left.vcomp z) (HodgeAtoms.hom_schemeStack_eq_of_iso
      (Pseudofunctor.StrongTrans.rightUnitor (StackOver.twoFibreProductFst t f).left))).trans
      ((HodgeAtoms.hom_schemeStack_eq_of_iso ef).trans hf)
  · dsimp only at hz
    rw [hz, chowProperPushforward_fundamental_of_equiv hZ hT e he pe,
      refinedGysin_id_fundamentalClass hZ hP f r hi n hn hdim]
  · change (schemeStackMap j).vcomp (d.left.vcomp
      ((StackOver.twoFibreProductFst (schemeOverStackMap g) f).left.vcomp
        (Over.Hom.left (𝟙 (schemeOverStack W).toOver)))) = _
    exact (congrArg (fun z => (schemeStackMap j).vcomp (d.left.vcomp z))
      (HodgeAtoms.hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.rightUnitor
        (StackOver.twoFibreProductFst (schemeOverStackMap g) f).left))).trans hb
end HodgeAtoms.Stack
