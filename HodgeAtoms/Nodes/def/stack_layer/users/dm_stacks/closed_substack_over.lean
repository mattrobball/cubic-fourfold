module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over

/-!
# A closed substack of a stack over a base, as a stack over the base

For a stack `X` over a scheme `B` and a closed substack `W` of `X`, the stack in groupoids of `W`
with the structure morphism `W ⟶ X ⟶ h_B`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A closed substack `W` of a stack `X` over `B`, as a stack over `B`: the stack in groupoids of
`W` (the full sub-pseudofunctor of `X` on the objects in `W`) with structure morphism the inclusion
`W ⟶ X` followed by the structure morphism `X ⟶ h_B`. -/
@[blueprint "def.stack_layer.users.dm_stacks.closed_substack_over"]
def ClosedSubstack.toStackOver {B : Scheme.{u}} (X : StackOver B) (W : ClosedSubstack X.X) :
    StackOver B where
  X := W.toStack
  toBase :=
    let P : X.X.toSchPseudofunctor.ObjectProperty := W.objects
    letI : P.IsClosedUnderMapObj := W.isClosedUnderMapObj
    Pseudofunctor.StrongTrans.vcomp P.ι X.toBase

/-- The underlying stack in groupoids of `W.toStackOver X` is `W.toStack`. -/
example {B : Scheme.{u}} (X : StackOver B) (W : ClosedSubstack X.X) :
    (W.toStackOver X).X = W.toStack := rfl

end HodgeAtoms.Stack
