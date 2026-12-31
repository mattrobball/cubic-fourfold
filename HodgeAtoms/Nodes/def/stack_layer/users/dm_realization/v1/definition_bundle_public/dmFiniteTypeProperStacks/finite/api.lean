module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open AlgebraicGeometry

namespace HodgeAtoms.Stack

@[blueprint "proper_stack_finite_type"]
theorem finiteTypeStack_of_proper {B : Scheme} (X : StackOver B)
    (h : dmFiniteTypeProperStacks.IsProperStack X) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack X := by
  exact h.1

end HodgeAtoms.Stack
