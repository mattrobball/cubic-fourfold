module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.space_rep_from_iso_classes
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.small_iso_classes_of_algebraic_stack
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.iso_class_presheaf_algebraic_of_thin

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order Limits
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Step of `genericChartPullbackSpreadSpaceRep`: a pullback of a proper
morphism of Deligne-Mumford stacks along a chart from a scheme, whose objects
all have only the identity automorphism, is represented by an algebraic
space. The 2-fibre product is a Deligne-Mumford stack over the chart scheme;
triviality of its relative inertia says the neutral section of the relative
inertia is an equivalence, which by the representability criterion for
morphisms of algebraic stacks (Stack 04YY) holds for the second projection,
and that projection being representable by algebraic spaces is exactly a
`SpaceRep`. -/
@[blueprint "space_rep_of_trivial_inertia_pullback"]
theorem spaceRepOfTrivialInertiaPullback {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (U' : Scheme.{u})
    (aV' : StackInGroupoids.Hom (schemeStack U') V.W.toStack)
    (htriv : ∀ (B : Scheme.{u}) (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left aV').obj ⟨op B⟩),
      ∀ α : x ⟶ x, α = 𝟙 x) :
    Nonempty (SpaceRep q.left aV') := by
  classical
  refine @spaceRep_from_isoClasses _ _ q.left _ aV' (fun b => ?_) ?hAlg ?hG ?hT
  · exact small_isoClasses_of_isDeligneMumford q.left
      (closedSubstack_inherits_stack_properties S W).1
      (closedSubstack_inherits_stack_properties X V).1 aV' b
  case hAlg =>
    haveI := fun b => small_isoClasses_of_isDeligneMumford q.left
      (closedSubstack_inherits_stack_properties S W).1
      (closedSubstack_inherits_stack_properties X V).1 aV' b
    refine isoClassPresheaf_isAlgebraicSpace_of_thin q.left ?_ ?_ aV' ?_
    · exact (closedSubstack_inherits_stack_properties S W).1
    · exact (closedSubstack_inherits_stack_properties X V).1
    · intro b c d
      refine ⟨fun α β => ?_⟩
      have hα : IsIso α := (Limits.CategoricalPullback.isIso_iff _ _ α).mpr
        ⟨((W.W.toStackOver S).X.isGroupoid b.unop).all_isIso α.fst,
          ((schemeStack U').isGroupoid b.unop).all_isIso α.snd⟩
      have h : β ≫ @inv _ _ _ _ α hα = 𝟙 c :=
        htriv b.unop c (β ≫ @inv _ _ _ _ α hα)
      have hι : @inv _ _ _ _ α hα ≫ α = 𝟙 d := @IsIso.inv_hom_id _ _ _ _ α hα
      calc α = (β ≫ @inv _ _ _ _ α hα) ≫ α := by rw [h, Category.id_comp]
        _ = β := by rw [Category.assoc, hι, Category.comp_id]
  case hG =>
    intro b
    exact twoFibreProduct_isGroupoid.{u, u + 1} q.left aV'
      (W.W.toStackOver S).X.isGroupoid (schemeStack U').isGroupoid b.unop
  case hT =>
    intro b c d
    refine ⟨fun α β => ?_⟩
    have hα : IsIso α := (Limits.CategoricalPullback.isIso_iff _ _ α).mpr
      ⟨((W.W.toStackOver S).X.isGroupoid b.unop).all_isIso α.fst,
        ((schemeStack U').isGroupoid b.unop).all_isIso α.snd⟩
    have h : β ≫ @inv _ _ _ _ α hα = 𝟙 c :=
      htriv b.unop c (β ≫ @inv _ _ _ _ α hα)
    have hι : @inv _ _ _ _ α hα ≫ α = 𝟙 d := @IsIso.inv_hom_id _ _ _ _ α hα
    calc α = (β ≫ @inv _ _ _ _ α hα) ≫ α := by rw [h, Category.id_comp]
      _ = β := by rw [Category.assoc, hι, Category.comp_id]
end HodgeAtoms.Stack
