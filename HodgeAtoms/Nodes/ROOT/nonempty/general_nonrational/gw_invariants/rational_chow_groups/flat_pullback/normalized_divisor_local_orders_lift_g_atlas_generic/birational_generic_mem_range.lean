module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The generic point of `|W|` lies in the range of the point map of the birational
open immersion `ν.birationalOpenMap`: that point map is an open embedding (a
representable open immersion of Deligne-Mumford stacks), so its range is a nonempty
open subset of the irreducible space `|W|`, and the generic point lies in every
nonempty open. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_g_atlas_generic.birational_generic_mem_range"]
theorem flat_pullback_normalized_divisor_local_orders_lift_g_atlas_generic_birational_generic_mem_range
    {K : Type u} [Field K] {Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack Y) (ν : normalizationDatum Y W)
    (w : dmFiniteTypeProperStacks.points W.W.toStack)
    (hw : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      w Set.univ) :
    w ∈ Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
      ν.birationalOpenMap.left)) := by
  obtain ⟨-, hf_spec⟩ :=
    Classical.choose_spec (points_map_continuous (Y := W.W.toStack) ν.birationalOpenMap.left)
  have hopen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
        ν.birationalOpenMap.left))) :=
    representableOpenImmersion_points_range_isOpen ν.birationalOpenMap.left
      ν.birationalOpenImmersion.representable _ hf_spec
  have hdense : @DenseRange _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) _
      (Classical.choose (points_map_continuous (Y := W.W.toStack) ν.birationalOpenMap.left)) :=
    ν.birationalDense
  have hdom : Nonempty (dmFiniteTypeProperStacks.points ν.birationalOpen.X) :=
    @DenseRange.nonempty _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) _ _ ⟨w⟩ hdense
  obtain ⟨a⟩ := hdom
  exact (@IsGenericPoint.mem_open_set_iff _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
    _ _ _ hw hopen).mpr ⟨_, Set.mem_univ _, a, rfl⟩

end HodgeAtoms.Stack
