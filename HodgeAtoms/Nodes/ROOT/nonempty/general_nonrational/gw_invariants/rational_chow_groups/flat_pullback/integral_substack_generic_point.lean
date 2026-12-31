module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- An integral closed substack has a generic point in its topological point space. -/
@[blueprint "dm_stack_integral_points_generic.integral_substack_generic_point"]
theorem integralClosedSubstack_exists_genericPoint {B : Scheme.{u}} {X : StackOver B}
    (Z : IntegralClosedSubstack X) :
    ∃ η : dmFiniteTypeProperStacks.points Z.W.toStack,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) η Set.univ :=
  integral_points_generic Z

end HodgeAtoms.Stack
