module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a closed substack `V` of a stack in groupoids `Y`, the map `|V| → |Y|` sending the class of
a field point of `V` to its class in `Y` is a closed embedding of point spaces. -/
@[blueprint "reduced_image.closed_substack_points_embedding"]
theorem ClosedSubstack.exists_isClosedEmbedding_points {Y : StackInGroupoids.{u}}
    (V : ClosedSubstack Y) :
    ∃ ι : dmFiniteTypeProperStacks.points V.toStack → dmFiniteTypeProperStacks.points Y,
      @Topology.IsClosedEmbedding _ _ (dmFiniteTypeProperStacks.pointsTopology V.toStack)
        (dmFiniteTypeProperStacks.pointsTopology Y) ι ∧
      ∀ a : StackFieldPoint V.toStack.toSchPseudofunctor,
        ι (show dmFiniteTypeProperStacks.points V.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          (show dmFiniteTypeProperStacks.points Y from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y) :=
    dmFiniteTypeProperStacks.pointsTopology Y
  exact ⟨V.pointsMap, ⟨V.pointsMap_embedding, V.pointsMap_isClosed_range⟩, fun a => rfl⟩

end HodgeAtoms.Stack
