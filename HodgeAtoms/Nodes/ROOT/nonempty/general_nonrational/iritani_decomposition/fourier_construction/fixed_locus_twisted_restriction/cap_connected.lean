module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_map_embedding
import TauCeti.Topology.Connected.Basic
public section
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

/-- The space of stack points of the chosen fixed component is connected. -/
theorem bigJFixed_cap_connected {F X : StackInGroupoids.{0}}
    {i : StackInGroupoids.Hom F X} {c : ConnectedComponents (StackPoints X)}
    (hi : IsStackConnectedComponentInclusion i c) :
    ConnectedSpace (StackPoints F) := by
  have he : Topology.IsEmbedding (show StackPoints F → StackPoints X from stackPointsMap i) := stackPointsMap_isEmbedding_of_isClosedImmersion i
    (isStackConnectedComponentInclusion_isClosedImmersion hi)
  apply connectedSpace_iff_univ.mpr
  apply he.isInducing.isConnected_image.mp
  erw [Set.image_univ, isStackConnectedComponentInclusion_range_eq hi]
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  change IsConnected ((ConnectedComponents.mk : StackPoints X → _) ⁻¹' {ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent
end HodgeAtoms
