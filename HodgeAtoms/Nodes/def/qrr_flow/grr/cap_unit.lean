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

/-- Evaluate the cap on the identity test, collapsing the pullback with the identity. -/
@[blueprint "HodgeAtoms.Stack.bivariantFundamental_identity"]
theorem bivariantFundamental_identity (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (hW : IsSeparatedDMFiniteType (schemeOverStack W)) {k : ℤ}
    {x : rationalChowGroup (schemeOverStack P).X k}
    {y : rationalChowGroup (schemeOverStack W).X (k-p)}
    (h : IsBivariantCap g c (𝟙 (schemeOverStack P).toOver) (schemeOverStackMap g)
      (𝟙 (schemeOverStack W).toOver) x y)
    (hx : schemeRationalChow P k ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ P.hom k) = x) :
    schemeRationalChow W (k-p) ((1 : ℚ) ⊗ₜ[ℤ]
      Stacks.Chow.chowPushforwardOfIso C₀ _ W.hom (pullback.fst g.left (𝟙 P.left)) rfl (k-p)
        (c.cap (𝟙 P.left) k (Stacks.Chow.fundamentalChowClass C₀ _ k))) = y := by
  let u := 𝟙 P.left
  let X₁ : Over S₀ := Over.mk (u ≫ P.hom)
  let q : X₁ ⟶ P := Over.homMk u rfl
  have : IsIso q.left := inferInstanceAs (IsIso (𝟙 P.left))
  have : LocallyOfFiniteType X₁.hom := inferInstanceAs (LocallyOfFiniteType (u ≫ P.hom))
  obtain ⟨hX, he, hp⟩ := bivariantCapIsoTest q hP
  have ha : (schemeOverStackMap q).left.vcomp (Over.Hom.left (𝟙 (schemeOverStack P).toOver)) =
      schemeStackMap u := by
    rw [schemeOverStackMap_left]
    exact HodgeAtoms.hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.rightUnitor (schemeStackMap u))
  have heq : chowProperPushforward ℂ k hX hP (schemeOverStackMap q) hp
      (schemeRationalChow X₁ k ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ X₁.hom k)) = x := by
    rw [schemeRationalChow_push X₁ P q k hX hP hp, LinearMap.baseChange_tmul,
      AddMonoidHom.coe_toIntLinearMap, Stacks.Chow.properChowPushforward_eq_chowPushforwardOfIso,
      Stacks.Chow.chowPushforwardOfIso_fundamentalChowClass]
    exact hx
  have hres := bivariantFundamental_eval h rfl u (schemeOverStackMap q) he ha hX hP hp heq
    (𝟙 (schemeOverStack W).toOver) (StackInGroupoids.Hom.isFiberwiseEquiv_id _) hW hW
    (dmStackProperIdentity _ hW) (pullback.fst g.left u) rfl (by
      rw [vcomp_assoc_schemeStack]
      exact (HodgeAtoms.hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.rightUnitor
        ((schemeStackMap (pullback.fst g.left u)).vcomp
          (Over.Hom.left (𝟙 (schemeOverStack W).toOver))))).trans
        (HodgeAtoms.hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.rightUnitor _)))
  rw [rationalChowReindex_rfl, (chowProperPushforward_id ℂ _ hW).2, LinearMap.id_apply] at hres
  exact hres
end HodgeAtoms.Stack
