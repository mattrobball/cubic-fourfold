module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every point of the point space of a separated finite-type Deligne–Mumford stack is generic in
the point-space image of an integral closed substack. -/
@[blueprint "birational_alg_space.strict_transform_exists.substack"]
theorem cyclePushforward_strict_transform_substack {B : Scheme.{u}} {X : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (x : dmFiniteTypeProperStacks.points X.X) :
    ∃ D : IntegralClosedSubstack X,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology X.X) x
        (Set.range D.W.pointsMap) := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  have hTclosed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (closure ({x} : Set (dmFiniteTypeProperStacks.points X.X))) := isClosed_closure
  have hTirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (closure ({x} : Set (dmFiniteTypeProperStacks.points X.X))) :=
    isIrreducible_singleton.closure
  obtain ⟨V, hV⟩ :=
    exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX _ hTclosed hTirr
  refine ⟨V, ?_⟩
  obtain ⟨ι, hι, hι_mk⟩ := ClosedSubstack.exists_isClosedEmbedding_points V.W
  have hι_eq : ι = V.W.pointsMap := by
    funext q
    induction q using Quot.ind with
    | _ a => exact hι_mk ⟨a.S, a.isSpecOfField, a.x⟩
  have hrange : Set.range ι =
      (closure ({x} : Set (dmFiniteTypeProperStacks.points X.X))) := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      induction p using Quot.ind with
      | _ a =>
        have hmk := hι_mk ⟨a.S, a.isSpecOfField, a.x⟩
        rw [hmk]
        exact (hV ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
    · intro hq
      induction q using Quot.ind with
      | _ a =>
        have hy : V.W.objects.prop ⟨op a.S⟩ a.x :=
          (hV ⟨a.S, a.isSpecOfField, a.x⟩).mpr hq
        refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hy⟩⟩, ?_⟩
        exact hι_mk ⟨a.S, a.isSpecOfField, ⟨a.x, hy⟩⟩
  rw [← hι_eq, hrange]
  exact isGenericPoint_closure

end HodgeAtoms.Stack
