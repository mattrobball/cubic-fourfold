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
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_comp
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_snd
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.comparisons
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

/-- In a diagram of scheme presentations of a family and its closed fibre,
the map representing the comparison on the closed fibre commutes with both
the projection to the test scheme and the map to the other base scheme. -/
theorem bivariantZeroProjection {X Y Z A B D W : Over S₀} {T H R C C' E : StackOver S₀}
    (u : A ⟶ X) (v : D ⟶ Z) (w : Y ⟶ X) (w₀ : B ⟶ A)
    (F : Z ⟶ Y) (F₀ : D ⟶ B) (π : Y.left ⟶ W.left) (π₀ : B.left ⟶ W.left)
    (x : StackOver.Hom (schemeOverStack X) T) (y : StackOver.Hom (schemeOverStack Y) H)
    (z : StackOver.Hom (schemeOverStack Z) R) (d : StackOver.Hom (schemeOverStack D) E)
    (a : StackOver.Hom (schemeOverStack A) C) (b : StackOver.Hom (schemeOverStack B) C')
    (j : StackOver.Hom C T) (j₁ : StackOver.Hom E R) (r : StackOver.Hom H T)
    (rC : StackOver.Hom C' C) (f : StackOver.Hom R H) (i : StackOver.Hom E C')
    (m : StackOver.Hom R T) (m₀ : StackOver.Hom E C)
    (p : StackOver.Hom H (schemeOverStack W)) (p₀ : StackOver.Hom C' (schemeOverStack W))
    (hx : x.left.IsFiberwiseEquiv) (hsq : IsTwoCartesian m₀.left j₁.left j.left m.left)
    (hm : Cell(R,T;f.left.vcomp r.left,m.left))
    (hir : Cell(E,C;i.left.vcomp rC.left,m₀.left))
    (hib : i.left.vcomp p₀.left = j₁.left.vcomp (f.left.vcomp p.left))
    (hu : a.left.vcomp j.left = (schemeStackMap u.left).vcomp x.left)
    (hv : d.left.vcomp j₁.left = (schemeStackMap v.left).vcomp z.left)
    (hw : Cell((schemeOverStack Y),T;y.left.vcomp r.left,(schemeOverStackMap w).left.vcomp x.left))
    (hw₀ : Cell((schemeOverStack B),C;b.left.vcomp rC.left,(schemeOverStackMap w₀).left.vcomp a.left))
    (hF : Cell((schemeOverStack Z),H;(schemeOverStackMap F).left.vcomp y.left,z.left.vcomp f.left))
    (hF₀ : Cell((schemeOverStack D),C';(schemeOverStackMap F₀).left.vcomp b.left,d.left.vcomp i.left))
    (hπ : y.left.vcomp p.left = schemeStackMap π)
    (hπ₀ : b.left.vcomp p₀.left = schemeStackMap π₀) :
    F₀.left ≫ w₀.left ≫ u.left = v.left ≫ F.left ≫ w.left ∧
    F₀.left ≫ π₀ = v.left ≫ F.left ≫ π := by
  have hu' : Cell((schemeOverStack A),T;a.left.vcomp j.left,(schemeOverStackMap u).left.vcomp x.left) :=
    ⟨eqToIso (by rw [schemeOverStackMap_left, hu])⟩
  have hv' : Cell((schemeOverStack D),R;d.left.vcomp j₁.left,(schemeOverStackMap v).left.vcomp z.left) :=
    ⟨eqToIso (by rw [schemeOverStackMap_left, hv])⟩
  constructor
  · rw [← Category.assoc]
    exact bivariantPresentationSnd v u (F ≫ w) (F₀ ≫ w₀) z d x a m m₀ j₁ j hx hsq hv' hu'
      (bivariantPresentationComp F w f r m hF hw hm)
      (bivariantPresentationComp F₀ w₀ i rC m₀ hF₀ hw₀ hir)
  · have h1 := bivariantPresentationProjection (e := b) (d := d) F₀ i ⟨hF₀.some.symm⟩ p₀.left
    have h2 := bivariantPresentationProjection (e := z) (d := d) v j₁ hv' (f.left.vcomp p.left)
    have h3 := bivariantPresentationProjection (e := y) (d := z) F f ⟨hF.some.symm⟩ p.left
    rw [hib, hπ₀, h2, h3, hπ] at h1
    apply strictTransform_schemeStackMap_injective
    change schemeStackMap (F₀.left ≫ π₀) = schemeStackMap (v.left ≫ F.left ≫ π)
    rw [schemeStackMap_comp_eq, schemeStackMap_comp_eq, schemeStackMap_comp_eq]
    exact h1.symm

end HodgeAtoms.Stack
