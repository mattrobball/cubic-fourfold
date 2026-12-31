module

import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

public noncomputable section

open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.ClosedSubstack

universe u

/-- A stack in groupoids as a closed substack of itself. -/
def top (Z : StackInGroupoids.{u}) : ClosedSubstack Z :=
  (top_isClosedSubstack Z).choose

/-- Every object belongs to the whole closed substack. -/
@[simp]
theorem top_objects_prop (Z : StackInGroupoids.{u}) :
    (top Z).objects.prop = ⊤ :=
  (top_isClosedSubstack Z).choose_spec

end HodgeAtoms.Stack.ClosedSubstack
