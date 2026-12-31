module
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion

public section

open AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The underlying morphism of a DM open immersion is a representable open immersion. -/
theorem dmStackOpenImmersion.representable {B : Scheme.{u}} {X Y : StackOver B}
    {f : StackOver.Hom Y X} (hf : dmStackOpenImmersion X Y f) :
    representableOpenImmersion X.X.toSchPseudofunctor Y.X.toSchPseudofunctor f.left :=
  hf.2.2.2.2.2.2

end HodgeAtoms.Stack
