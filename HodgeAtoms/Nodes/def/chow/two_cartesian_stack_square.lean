module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The given four arrows admit a 2-Cartesian square. -/
@[blueprint "two_cartesian_stack_square"]
def IsTwoCartesian {A B C D : StackInGroupoids.{u}}
    (top : StackInGroupoids.Hom A B) (left : StackInGroupoids.Hom A C)
    (right : StackInGroupoids.Hom B D) (bottom : StackInGroupoids.Hom C D) : Prop :=
  ∃ sq : TwoCartesianSquare right bottom,
    sq.apex = A.toSchPseudofunctor ∧ HEq sq.fst top ∧ HEq sq.snd left

end HodgeAtoms.Stack
