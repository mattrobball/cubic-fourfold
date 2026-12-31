module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
import all HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Build an `IsStackConnectedComponentInclusion` from its three clauses: an open immersion,
a closed immersion, and the image on stack points equal to the fibre of the connected-component
quotient. -/
theorem isStackConnectedComponentInclusion_mk {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {c : ConnectedComponents (StackPoints X)}
    (hopen : representableOpenImmersion X.toSchPseudofunctor F.toSchPseudofunctor i)
    (hclosed : HodgeAtoms.Stack.IsClosedImmersion i)
    (hrange : Set.range (stackPointsMap i) =
      {x : StackPoints X | ConnectedComponents.mk x = c}) :
    IsStackConnectedComponentInclusion i c := by
  exact ⟨hopen, hclosed, hrange⟩

/-- The inclusion of a connected component is a representable open immersion. -/
theorem isStackConnectedComponentInclusion_open {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {c : ConnectedComponents (StackPoints X)}
    (h : IsStackConnectedComponentInclusion i c) :
    representableOpenImmersion X.toSchPseudofunctor F.toSchPseudofunctor i :=
  h.1

end HodgeAtoms.Stack
