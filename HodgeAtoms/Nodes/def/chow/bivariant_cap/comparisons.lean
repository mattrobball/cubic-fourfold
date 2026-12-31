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

/-- The square of `T'` over `T` along `W ⟶ P`. -/
local notation "Sq(" a "," r "," b ")" => IsTwoCartesian (Over.Hom.left r) (Over.Hom.left b) (Over.Hom.left a)
  (Over.Hom.left (schemeOverStackMap g))

/-- The comparison of two scheme presentations, together with a retraction for
the second presentation computing the comparison on the first. -/
theorem bivariantPresentationIso {X Y : Over S₀} {T : StackOver S₀}
    (e : StackOver.Hom (schemeOverStack X) T) (d : StackOver.Hom (schemeOverStack Y) T)
    (he : e.left.IsFiberwiseEquiv) (hd : d.left.IsFiberwiseEquiv) :
    ∃ (q : X ⟶ Y) (i : StackOver.Hom T (schemeOverStack Y)), IsIso q.left ∧
      (schemeOverStackMap q).left.IsFiberwiseEquiv ∧
      Cell((schemeOverStack X),T;(schemeOverStackMap q).left.vcomp d.left,e.left) ∧
      e.left.vcomp i.left = schemeStackMap q.left ∧
      d.left.vcomp i.left = 𝟙 (schemeStack Y.left).toSchPseudofunctor := by
  obtain ⟨i, hi, ⟨hid⟩, ⟨hdi⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv d hd
  obtain ⟨q, hq⟩ := exists_schemeOverStackMap cmp(e,i;(schemeOverStack X),(schemeOverStack Y))
  have h : e.left.vcomp i.left = (schemeOverStackMap q).left := congrArg Over.Hom.left hq
  have hq' := h.trans (schemeOverStackMap_left q)
  have hqequiv : (schemeOverStackMap q).left.IsFiberwiseEquiv := h ▸ he.comp hi
  refine ⟨q, i, isIso_of_schemeStackMap_isFiberwiseEquiv _ ?_, hqequiv, ?_, hq',
    HodgeAtoms.hom_schemeStack_eq_of_iso hdi⟩
  · rw [← schemeOverStackMap_left]
    exact hqequiv
  · rw [← h]
    exact ⟨Pseudofunctor.StrongTrans.associator e.left i.left d.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) e.left hid ≪≫
      Pseudofunctor.StrongTrans.rightUnitor e.left⟩

/-- A comparison between scheme presentations respects the maps induced by
any morphism from the presented stack to a scheme. -/
theorem bivariantPresentationOver {X Y : Over S₀} {T : StackOver S₀}
    {e : StackOver.Hom (schemeOverStack X) T} {d : StackOver.Hom (schemeOverStack Y) T}
    (q : X ⟶ Y)
    (h : Cell((schemeOverStack X),T;(schemeOverStackMap q).left.vcomp d.left,e.left))
    {Z : Scheme.{0}} (a : StackInGroupoids.Hom T.X (schemeStack Z))
    (u : X.left ⟶ Z) (v : Y.left ⟶ Z)
    (hu : e.left.vcomp a = schemeStackMap u) (hv : d.left.vcomp a = schemeStackMap v) :
    q.left ≫ v = u := by
  apply strictTransform_schemeStackMap_injective
  change schemeStackMap (q.left ≫ v) = schemeStackMap u
  rw [schemeStackMap_comp_eq, ← hu, ← hv, ← schemeOverStackMap_left, vcomp_assoc_schemeStack]
  exact HodgeAtoms.hom_schemeStack_eq_of_iso
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h.some a)

/-- A commuting square of presentations computes the composite to the target
scheme after applying a map out of the base stack. -/
theorem bivariantPresentationProjection {X Y : Over S₀} {T T' : StackOver S₀}
    {e : StackOver.Hom (schemeOverStack X) T} {d : StackOver.Hom (schemeOverStack Y) T'}
    (v : Y ⟶ X) (r : StackOver.Hom T' T)
    (h : Cell((schemeOverStack Y),T;d.left.vcomp r.left,(schemeOverStackMap v).left.vcomp e.left))
    {Z : Scheme.{0}} (i : StackInGroupoids.Hom T.X (schemeStack Z)) :
    d.left.vcomp (r.left.vcomp i) = (schemeStackMap v.left).vcomp (e.left.vcomp i) := by
  rw [← schemeOverStackMap_left, vcomp_assoc_schemeStack, vcomp_assoc_schemeStack]
  exact HodgeAtoms.hom_schemeStack_eq_of_iso
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h.some i)

end HodgeAtoms.Stack
