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

/-- Pasting the five comparison cells identifies the two composites of the
remaining face after composition with the terminal presentation. -/
theorem bivariantCubePost {𝒞 : Type*} [Bicategory 𝒞] {A B C D Y Y' T T' : 𝒞}
    (v : B ⟶ A) (w : D ⟶ C) (q : A ⟶ C) (q' : B ⟶ D)
    (e : A ⟶ Y) (e' : B ⟶ Y') (d : C ⟶ T) (d' : D ⟶ T')
    (f : Y ⟶ T) (f' : Y' ⟶ T') (s : Y' ⟶ Y) (r : T' ⟶ T)
    (hs : f' ≫ r ≅ s ≫ f) (he : e' ≫ s ≅ v ≫ e) (ht : d' ≫ r ≅ w ≫ d)
    (hq : q ≫ d ≅ e ≫ f) (hq' : q' ≫ d' ≅ e' ≫ f') :
    Nonempty ((q' ≫ w) ≫ d ≅ (v ≫ q) ≫ d) :=
  ⟨α_ q' w d ≪≫ Bicategory.whiskerLeftIso q' ht.symm ≪≫ (α_ q' d' r).symm ≪≫
    Bicategory.whiskerRightIso hq' r ≪≫ α_ e' f' r ≪≫ Bicategory.whiskerLeftIso e' hs ≪≫
    (α_ e' s f).symm ≪≫ Bicategory.whiskerRightIso he f ≪≫ α_ v e f ≪≫
    Bicategory.whiskerLeftIso v hq.symm ≪≫ (α_ v q d).symm⟩

/-- Scheme maps comparing the two presentations in a Cartesian square
commute with the projections to the test schemes. -/
theorem bivariantPresentationSnd {A B C D : Over S₀} {Y Y' T T' : StackOver S₀}
    (v : B ⟶ A) (w : D ⟶ C) (q : A ⟶ C) (q' : B ⟶ D)
    (e : StackOver.Hom (schemeOverStack A) Y) (e' : StackOver.Hom (schemeOverStack B) Y')
    (d : StackOver.Hom (schemeOverStack C) T) (d' : StackOver.Hom (schemeOverStack D) T')
    (f : StackOver.Hom Y T) (f' : StackOver.Hom Y' T')
    (s : StackOver.Hom Y' Y) (r : StackOver.Hom T' T)
    (hd : d.left.IsFiberwiseEquiv) (hs : IsTwoCartesian f'.left s.left r.left f.left)
    (he : Cell((schemeOverStack B),Y;e'.left.vcomp s.left,(schemeOverStackMap v).left.vcomp e.left))
    (ht : Cell((schemeOverStack D),T;d'.left.vcomp r.left,(schemeOverStackMap w).left.vcomp d.left))
    (hq : Cell((schemeOverStack A),T;(schemeOverStackMap q).left.vcomp d.left,e.left.vcomp f.left))
    (hq' : Cell((schemeOverStack B),T';(schemeOverStackMap q').left.vcomp d'.left,e'.left.vcomp f'.left)) :
    q'.left ≫ w.left = v.left ≫ q.left := by
  obtain ⟨i, _, _, ⟨di⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv d hd
  obtain ⟨c⟩ := bivariantCubePost (𝒞 := SchPseudofunctor.{0}) (schemeOverStackMap v).left
    (schemeOverStackMap w).left (schemeOverStackMap q).left (schemeOverStackMap q').left
    e.left e'.left d.left d'.left f.left f'.left s.left r.left
    (nonempty_iso_of_isTwoCartesian hs).some he.some ht.some hq.some hq'.some
  have cancel {X Y Z : SchPseudofunctor.{0}} {a b : X ⟶ Y} {g : Y ⟶ Z}
      (i : Z ⟶ Y) (di : g ≫ i ≅ 𝟙 Y) (c : a ≫ g ≅ b ≫ g) : Nonempty (a ≅ b) :=
    ⟨(ρ_ a).symm ≪≫ Bicategory.whiskerLeftIso a di.symm ≪≫ (α_ a g i).symm ≪≫
      Bicategory.whiskerRightIso c i ≪≫ α_ b g i ≪≫ Bicategory.whiskerLeftIso b di ≪≫ ρ_ b⟩
  apply strictTransform_schemeStackMap_injective
  change schemeStackMap (q'.left ≫ w.left) = schemeStackMap (v.left ≫ q.left)
  rw [schemeStackMap_comp_eq, schemeStackMap_comp_eq, ← schemeOverStackMap_left,
    ← schemeOverStackMap_left, ← schemeOverStackMap_left, ← schemeOverStackMap_left]
  exact HodgeAtoms.hom_schemeStack_eq_of_iso
    (cancel i.left di c).some

end HodgeAtoms.Stack
