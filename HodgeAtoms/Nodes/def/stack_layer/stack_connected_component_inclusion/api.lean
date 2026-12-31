module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
import all HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If `i` exhibits `F` as the open-and-closed component `c` of `X`, then `i` is a closed
immersion of stacks. -/
theorem isStackConnectedComponentInclusion_isClosedImmersion {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {c : ConnectedComponents (StackPoints X)}
    (h : IsStackConnectedComponentInclusion i c) : HodgeAtoms.Stack.IsClosedImmersion i :=
  h.2.1

/-- If `i` exhibits `F` as the open-and-closed component `c` of `X`, then the range of the
induced map on stack points is the fibre of the connected-component quotient over `c`. -/
theorem isStackConnectedComponentInclusion_range_eq {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {c : ConnectedComponents (StackPoints X)}
    (h : IsStackConnectedComponentInclusion i c) :
    Set.range (stackPointsMap i) =
      {x : StackPoints X | ConnectedComponents.mk x = c} :=
  h.2.2

end HodgeAtoms.Stack
