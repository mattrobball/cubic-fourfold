module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import Mathlib.Topology.Connected.Clopen

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A component with its open-and-closed stack structure, indexed by the
connected-component quotient of the actual topological space of stack points. -/
@[blueprint "stack_connected_component_inclusion"]
def IsStackConnectedComponentInclusion {F X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (c : ConnectedComponents (StackPoints X)) : Prop :=
  representableOpenImmersion X.toSchPseudofunctor F.toSchPseudofunctor i ∧
    IsClosedImmersion i ∧
    Set.range (stackPointsMap i) =
      {x : StackPoints X | ConnectedComponents.mk x = c}

end HodgeAtoms.Stack
