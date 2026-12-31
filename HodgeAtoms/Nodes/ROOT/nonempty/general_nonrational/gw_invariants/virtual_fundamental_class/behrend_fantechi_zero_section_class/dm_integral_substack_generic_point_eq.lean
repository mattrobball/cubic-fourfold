module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_separated
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Scheme points representing generic points of an integral closed substack determine the same
point of that substack. -/
@[blueprint "dm_integral_substack_generic_point_eq"]
theorem integralSubstack_genericPoint_eq
    {B : Scheme.{u}} (X : StackOver B) (Z : IntegralClosedSubstack X)
    {A C : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack A) Z.W.toStack) (a : A)
    (ha : IsGenericPoint (StackPoints.ofScheme p a) Set.univ)
    (q : StackInGroupoids.Hom (schemeStack C) Z.W.toStack) (b : C)
    (hb : IsGenericPoint (StackPoints.ofScheme q b) Set.univ) :
    StackPoints.ofScheme p a = StackPoints.ofScheme q b :=
  stackPoints_generic_eq_qs_base (Z.W.toStackOver X)
    ⟨closedSubstack_is_delignemumford X Z, closedSubstack_is_separated X Z,
      closedSubstack_is_finite_type X Z⟩
    _ _ ha hb

end HodgeAtoms.Stack
