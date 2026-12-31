module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder_existsUnique
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack.IntegralSubstack

/-- The generic stabilizer order is the unique natural number satisfying its defining condition. -/
@[blueprint "generic_stabilizer_order_eq_choose"]
theorem genericStabilizerOrder_eq_choose {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) :
    genericStabilizerOrder X W =
      Classical.choose (genericStabilizerOrder_existsUnique X W).exists :=
  (genericStabilizerOrder_existsUnique X W).unique
    (Classical.epsilon_spec (genericStabilizerOrder_existsUnique X W).exists)
    (Classical.choose_spec (genericStabilizerOrder_existsUnique X W).exists)

end HodgeAtoms.Stack.IntegralSubstack
