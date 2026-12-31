module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- An integral closed substack generic over a point whose image is generic in the
target integral closed substack is contained in its scheme-theoretic inverse image.
Step of `exists_inverseImageComponent_of_etale_chart_generic_point`. -/
@[blueprint "stack_etale_chart_contained_of_generic_range"]
theorem isContainedInInverseImage_of_generic_range_pointsMap
    {B : Scheme.{u}} {X Y : StackOver B} (f : StackOver.Hom X Y)
    (W : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (ξ : dmFiniteTypeProperStacks.points X.X)
    (φ : dmFiniteTypeProperStacks.points X.X → dmFiniteTypeProperStacks.points Y.X)
    (hφcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (dmFiniteTypeProperStacks.pointsTopology Y.X) φ)
    (hφmk : ∀ a : StackFieldPoint X.X.toSchPseudofunctor,
      φ (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (f.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩))
    (hξ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology X.X) ξ
      (Set.range Z.W.pointsMap))
    (hφξ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Y.X) (φ ξ)
      (Set.range W.W.pointsMap)) :
    IsContainedInInverseImage f.left W.W Z.W := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  obtain ⟨ιZ, hιZ, hιZ_mk⟩ := Z.W.exists_isClosedEmbedding_points
  have hιZ_eq : ιZ = Z.W.pointsMap := by
    funext q
    induction q using Quot.ind with
    | _ a => exact hιZ_mk ⟨a.S, a.isSpecOfField, a.x⟩
  obtain ⟨ιW, hιW, hιW_mk⟩ := W.W.exists_isClosedEmbedding_points
  have hιW_eq : ιW = W.W.pointsMap := by
    funext q
    induction q using Quot.ind with
    | _ a => exact hιW_mk ⟨a.S, a.isSpecOfField, a.x⟩
  have hfield : ∀ a : StackFieldPoint Z.W.toStack.toSchPseudofunctor,
      W.W.objects.prop ⟨op a.S⟩
        ((((Z.W.inclusionOver X).left.vcomp f.left).app ⟨op a.S⟩).toFunctor.obj a.x) := by
    intro a
    have hqX : (show dmFiniteTypeProperStacks.points X.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) =
        Z.W.pointsMap (show dmFiniteTypeProperStacks.points Z.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) := by
      rw [← hιZ_eq]
      exact (hιZ_mk ⟨a.S, a.isSpecOfField, a.x⟩).symm
    have hqclosure : (show dmFiniteTypeProperStacks.points X.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ closure ({ξ} : Set _) := by
      have hmem : (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ Set.range Z.W.pointsMap :=
        ⟨_, hqX.symm⟩
      rwa [← hξ.def] at hmem
    have hφclosure : φ (show dmFiniteTypeProperStacks.points X.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ closure ({φ ξ} : Set _) := by
      have h := image_closure_subset_closure_image (s := {ξ}) hφcont
        ⟨_, hqclosure, rfl⟩
      rwa [Set.image_singleton] at h
    have hφrange : φ (show dmFiniteTypeProperStacks.points X.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ Set.range W.W.pointsMap := by
      rwa [hφξ.def] at hφclosure
    obtain ⟨ηWpt, hηWpt⟩ := hφrange
    obtain ⟨⟨Sη, hSη, bx⟩, hb⟩ :=
      Quot.exists_rep (show StackPoints W.W.toStack from ηWpt)
    have hclass : (show dmFiniteTypeProperStacks.points Y.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩) =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨Sη, hSη, bx.obj⟩) := by
      calc (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩)
          = φ (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) :=
            (hφmk ⟨a.S, a.isSpecOfField, a.x.obj⟩).symm
        _ = W.W.pointsMap ηWpt := hηWpt.symm
        _ = (show dmFiniteTypeProperStacks.points Y.X from
              Quot.mk _ ⟨Sη, hSη, bx.obj⟩) := by
            rw [← hb, ← hιW_eq]
            exact hιW_mk ⟨Sη, hSη, bx⟩
    show W.W.objects.prop ⟨op a.S⟩
      ((f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj)
    exact W.W.mem_of_points_eq
      ⟨a.S, a.isSpecOfField, (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩
      ⟨Sη, hSη, bx.obj⟩ hclass bx.property
  refine (isContainedInInverseImage_iff f.left W.W Z.W).mpr fun T x hx => ?_
  rw [inverseImage_prop_iff]
  exact IntegralClosedSubstack.map_mem_of_fieldPoints Z
    ((Z.W.inclusionOver X).left.vcomp f.left) W.W hfield T ⟨x, hx⟩

end HodgeAtoms.Stack
