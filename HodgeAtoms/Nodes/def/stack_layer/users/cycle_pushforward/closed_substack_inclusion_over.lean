module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

/-!
# The inclusion of a closed substack of a stack over a base, as a morphism over the base

For a stack `X` over a scheme `B` and a closed substack `W` of `X`, the inclusion `W ⟶ X` is a
morphism of stacks over `B` from `W.toStackOver X` to `X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The inclusion of a closed substack `W` of a stack `X` over `B` into `X`, as a morphism of
stacks over `B` (it preserves structure maps by the definition of the structure map of `W`). -/
@[blueprint "def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over"]
def ClosedSubstack.inclusionOver {B : Scheme.{u}} (X : StackOver B) (W : ClosedSubstack X.X) :
    StackOver.Hom (W.toStackOver X) X :=
  let P : X.X.toSchPseudofunctor.ObjectProperty := W.objects
  letI : P.IsClosedUnderMapObj := W.isClosedUnderMapObj
  CategoryTheory.Over.homMk P.ι rfl

end HodgeAtoms.Stack
