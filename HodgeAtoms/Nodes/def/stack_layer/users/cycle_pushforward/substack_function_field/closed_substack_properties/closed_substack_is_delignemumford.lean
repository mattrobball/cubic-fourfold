module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_separated
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For a stack `X` over `B` and an integral closed substack `W` of `X` (which in particular
packages that `X` is Deligne--Mumford), the underlying closed substack `W.W.toStack` is
Deligne--Mumford. -/
@[blueprint "closed_substack_is_delignemumford"]
theorem closedSubstack_is_delignemumford {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) : IsDeligneMumford W.W.toStack :=
  ⟨(closedSubstack_is_separated X W).1, W.etaleAtlas_exists⟩

end HodgeAtoms.Stack
