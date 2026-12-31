module

public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Unfolding equation for `StackFunctionFieldPullback`: it is the substack pullback
along the inclusion followed by the stack morphism. -/
theorem stackFunctionFieldPullback_eq_substack {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (S T : StackOver B)
    (W : IntegralClosedSubstack S) (Z : IntegralClosedSubstack T)
    (g : StackOver.Hom T (W.W.toStackOver S))
    (ψ : substackFunctionField S W →+* substackFunctionField T Z) :
    StackFunctionFieldPullback S T W Z g ψ =
      SubstackFunctionFieldPullback S T W Z
        (show (Z.W.toStackOver T).toOver ⟶ (W.W.toStackOver S).toOver from
          ClosedSubstack.inclusionOver T Z.W ≫ g) ψ := by
  unfold StackFunctionFieldPullback
  rfl

end HodgeAtoms.Stack.IntegralSubstack
