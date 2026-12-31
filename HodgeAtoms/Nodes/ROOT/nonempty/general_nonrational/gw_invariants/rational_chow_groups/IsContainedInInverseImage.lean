module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

public noncomputable section

open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A closed substack lies in the scheme-theoretic inverse image when its object property
implies the inverse image of the target's object property on every fibre. -/
@[blueprint "HodgeAtoms.Stack.IsContainedInInverseImage"]
def IsContainedInInverseImage {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (V : ClosedSubstack Y) (Z : ClosedSubstack X) : Prop :=
  Z.objects.prop ≤ (HodgeAtoms.Stack.inverseImage f V.objects).prop

end HodgeAtoms.Stack
