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


import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.comparisons
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.exists
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_cancel
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_functoriality
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_compare
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_square
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_reflect
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_snd
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Restriction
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

/-- A scheme map presenting a proper morphism between stacks is proper, and
pushing a rational cycle through either side of the presentation square agrees. -/
theorem bivariantPushChart {X Y : Over S₀} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {R T : StackOver S₀} (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hY : IsSeparatedDMFiniteType (schemeOverStack Y))
    (hR : IsSeparatedDMFiniteType R) (hT : IsSeparatedDMFiniteType T)
    {e : StackOver.Hom (schemeOverStack X) R} {d : StackOver.Hom (schemeOverStack Y) T}
    {f : StackOver.Hom R T} (he : IsProperMorphismDMStacks hX hR e)
    (hd : IsProperMorphismDMStacks hY hT d) (hf : IsProperMorphismDMStacks hR hT f)
    (q : X ⟶ Y)
    (hc : Cell((schemeOverStack X),T;(schemeOverStackMap q).left.vcomp d.left,e.left.vcomp f.left)) :
    ∃ _ : IsProper q.left, ∀ (k : ℤ) (z : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ X.hom k),
      chowProperPushforward ℂ k hY hT d hd
        (schemeRationalChow Y k ((Stacks.Chow.properChowPushforward C₀ X.hom Y.hom q.left (Over.w q) k
          (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ z)) =
      chowProperPushforward ℂ k hR hT f hf
        (chowProperPushforward ℂ k hX hR e he (schemeRationalChow X k z)) := by
  have hq := isProper_of_comp hX hY hT (schemeOverStackMap q) d cmp(e,f;(schemeOverStack X),T)
    hc (dmStackProperComposition hX hR hT e f he hf)
  have h : IsProper q.left := isProper_of_schemeOverStackMap q hq
  refine ⟨h, fun k z => ?_⟩
  rw [← schemeRationalChow_push X Y q k hX hY hq z]
  exact chowProperPushforward_comp_eq_of_cell hX hY hT hR hq hd he hf hc k _

/-- In a triangle of proper scheme maps with one side an isomorphism, a
rational class whose image under the isomorphism equals the push along the
composite is itself the push along the first side. -/
theorem bivariantPushCancelIso {A B J : Over S₀}
    [LocallyOfFiniteType A.hom] [LocallyOfFiniteType B.hom] [LocallyOfFiniteType J.hom]
    (q : A ⟶ B) (v : A ⟶ J) [IsProper q.left] [IsProper v.left]
    (e : B.left ≅ J.left) (he : e.hom ≫ J.hom = B.hom) (hq : q.left ≫ e.hom = v.left)
    (k : ℤ) (x : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ A.hom k)
    (y : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ B.hom k)
    (h : (Stacks.Chow.properChowPushforward C₀ B.hom J.hom e.hom he k
        (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ y =
      (Stacks.Chow.properChowPushforward C₀ A.hom J.hom v.left (Over.w v) k
        (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ x) :
    y = (Stacks.Chow.properChowPushforward C₀ A.hom B.hom q.left (Over.w q) k
      (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ x := by
  have hi : e.inv ≫ B.hom = J.hom := by rw [← he, Iso.inv_hom_id_assoc]
  have hv : v.left ≫ e.inv = q.left := by rw [← hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let a := (Stacks.Chow.properChowPushforward C₀ J.hom B.hom e.inv hi k
    (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ
  refine Eq.trans ?_ ((congrArg a h).trans ?_)
  · clear h
    induction y using TensorProduct.inductionOn with
    | add b c hb hc => rw [map_add, map_add, ← hb, ← hc]
    | tmul b t =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      exact congrArg (fun u => b ⊗ₜ[ℤ] u)
        ((Stacks.Chow.chowPushforwardOfIso_id C₀ B.hom k t).symm.trans
          (Stacks.Chow.properChowPushforward_comp_apply C₀ B.hom J.hom B.hom e.hom e.inv (𝟙 _)
            e.hom_inv_id he hi (Category.id_comp _) k
            (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)
            (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)
            (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _) t))
  · clear h
    induction x using TensorProduct.inductionOn with
    | add b c hb hc => rw [map_add, map_add, map_add, hb, hc]
    | tmul b t =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      exact congrArg (fun u => b ⊗ₜ[ℤ] u)
        (Stacks.Chow.properChowPushforward_comp_apply C₀ A.hom J.hom B.hom v.left e.inv q.left
          hv (Over.w v) hi (Over.w q) k
          (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)
          (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)
          (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _) t).symm

end HodgeAtoms.Stack
