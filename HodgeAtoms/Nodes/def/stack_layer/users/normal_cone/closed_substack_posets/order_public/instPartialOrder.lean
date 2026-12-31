module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.ClosedSubstack

universe u

/-- Closed substacks are ordered by inclusion in each fibre. -/
instance instPartialOrder {Z : StackInGroupoids.{u}} : PartialOrder (ClosedSubstack Z) :=
  PartialOrder.lift (fun W : ClosedSubstack Z => W.objects.prop)
    (fun _ _ h => ClosedSubstack.ext (congrArg Pseudofunctor.ObjectProperty.mk h))


end HodgeAtoms.Stack.ClosedSubstack
