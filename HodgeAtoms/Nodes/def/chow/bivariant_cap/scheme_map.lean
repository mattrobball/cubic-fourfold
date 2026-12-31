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
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.strict_transform_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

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

/-- The map of stacks attached to a map of schemes over the base. -/
noncomputable def schemeOverStackMap {X Y : Over S₀} (f : X ⟶ Y) : StackOver.Hom (schemeOverStack X) (schemeOverStack Y) :=
  Over.homMk (schemeStackMap f.left)
    ((schemeStackMap_comp_eq f.left Y.hom).symm.trans (congrArg schemeStackMap (Over.w f)))

/-- A closed substack of the stack of a scheme is the stack of a scheme. -/
theorem exists_scheme_of_isClosedImmersion {F Z : StackOver S₀} (w : StackOver.Hom F Z) (hw : HodgeAtoms.Stack.IsClosedImmersion w.left) (X : Over S₀)
    (e : StackOver.Hom (schemeOverStack X) Z) (he : e.left.IsFiberwiseEquiv) :
    ∃ (U : Over S₀) (e' : StackOver.Hom (schemeOverStack U) F), e'.left.IsFiberwiseEquiv := by
  obtain ⟨V, i, k, hi, hsq⟩ := exists_scheme_closed_chart (X := F.X) (Y := Z.X) (T := X.left) w.left hw e.left
  have hk := isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hsq he
  obtain ⟨s⟩ := nonempty_iso_of_isTwoCartesian hsq
  let I : StackOver.Hom (schemeOverStack (Over.mk (i ≫ X.hom))) (schemeOverStack X) :=
    schemeOverStackMap (Over.homMk i rfl)
  obtain ⟨k', hk'⟩ := exists_over_hom w I e k ⟨s⟩
  exact ⟨Over.mk (i ≫ X.hom), k', hk' ▸ hk⟩

/-- Every map of stacks of schemes over the base comes from a map of schemes. -/
theorem exists_schemeOverStackMap {X Y : Over S₀} (f : StackOver.Hom (schemeOverStack X) (schemeOverStack Y)) :
    ∃ g : X ⟶ Y, f = schemeOverStackMap g := by
  obtain ⟨s, ⟨i⟩⟩ := exists_schemeStackMap_iso (S := Y.left) (U := X.left) f.left
  have hs : f.left = schemeStackMap s := hom_schemeStack_eq_of_iso (X := schemeStack X.left) («S» := Y.left) i
  have hw : s ≫ Y.hom = X.hom := by
    apply strictTransform_schemeStackMap_injective
    change schemeStackMap (s ≫ Y.hom) = schemeStackMap X.hom
    rw [schemeStackMap_comp_eq]
    exact (congrArg (fun k : StackInGroupoids.Hom (schemeStack X.left) (schemeStack Y.left) =>
      k.vcomp (schemeStackMap Y.hom)) hs).symm.trans (Over.w f)
  refine ⟨Over.homMk s hw, ?_⟩
  apply Over.OverMorphism.ext
  exact hs

/-- A scheme whose stack is of finite type is locally of finite type. -/
theorem locallyOfFiniteType_of_schemeOverStack {X : Over S₀} (hX : IsSeparatedDMFiniteType (schemeOverStack X)) :
    LocallyOfFiniteType X.hom := by
  obtain ⟨hAlg, A, -, hA⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff _).mp hX.2.2
  have hl := (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff (schemeOverStack X)).mpr ⟨hAlg, A, hA⟩
  have hl' := chartStr_locallyOfFiniteType (schemeOverStack X) hl (schemeStackMap (𝟙 X.left))
    (schemeStackMap_isRepresentableWith_smooth _)
  change LocallyOfFiniteType ((𝟙 X.left ≫ 𝟙 X.left) ≫ X.hom) at hl'
  simpa only [Category.id_comp] using hl'

end HodgeAtoms.Stack
