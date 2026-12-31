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
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.strict_transform_closed_substack
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.torsor_atlas
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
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

/-- The composite of the scheme maps in two presentation squares represents
any stack map isomorphic to the composite of their horizontal maps. -/
theorem bivariantPresentationComp {X Y Z : Over S₀} {R H T : StackOver S₀}
    {e : StackOver.Hom (schemeOverStack X) R} {d : StackOver.Hom (schemeOverStack Y) H}
    {a : StackOver.Hom (schemeOverStack Z) T}
    (q : X ⟶ Y) (v : Y ⟶ Z) (f : StackOver.Hom R H) (r : StackOver.Hom H T)
    (m : StackOver.Hom R T)
    (hq : Cell((schemeOverStack X),H;(schemeOverStackMap q).left.vcomp d.left,e.left.vcomp f.left))
    (hv : Cell((schemeOverStack Y),T;d.left.vcomp r.left,(schemeOverStackMap v).left.vcomp a.left))
    (hm : Cell(R,T;f.left.vcomp r.left,m.left)) :
    Cell((schemeOverStack X),T;(schemeOverStackMap (q ≫ v)).left.vcomp a.left,e.left.vcomp m.left) := by
  have h : (schemeOverStackMap (q ≫ v)).left =
      (schemeOverStackMap q).left.vcomp (schemeOverStackMap v).left := by
    rw [schemeOverStackMap_left, schemeOverStackMap_left, schemeOverStackMap_left]
    exact schemeStackMap_comp_eq q.left v.left
  rw [h]
  exact ⟨Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeOverStackMap q).left hv.some.symm ≪≫
    (Pseudofunctor.StrongTrans.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hq.some r.left ≪≫
    Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) e.left hm.some⟩

/-- Changing the degree index of a class pushed from a scheme chart is
equivalent to changing the index on the rational scheme class before pushing. -/
theorem bivariantChartReindex {Y : Over S₀} [LocallyOfFiniteType Y.hom] {H : StackOver S₀}
    (hY : IsSeparatedDMFiniteType (schemeOverStack Y)) (hH : IsSeparatedDMFiniteType H)
    {d : StackOver.Hom (schemeOverStack Y) H} (hd : IsProperMorphismDMStacks hY hH d)
    {k l : ℤ} (h : k = l) (z : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ Y.hom k) :
    rationalChowReindex h (chowProperPushforward ℂ k hY hH d hd (schemeRationalChow Y k z)) =
      chowProperPushforward ℂ l hY hH d hd (schemeRationalChow Y l
        (cast (congrArg (fun n => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ Y.hom n) h) z)) := by
  subst l
  exact rationalChowReindex_rfl _

end HodgeAtoms.Stack
