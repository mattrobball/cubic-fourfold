module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Properties
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

/-!
# Integral closed substacks

New-layer restatement (stacks over any base scheme `B`, any universe `u`) of the old
`IntegralClosedSubstack` (stated there over `Spec ℂ`; nothing in it uses the complex numbers),
with the closed substack as a stack in groupoids.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A closed substack `W` of a stack in groupoids `Z`, as a stack in groupoids: the full
sub-pseudofunctor of `Z` on the objects in `W`. -/
@[blueprint "def.stack_layer.users.dm_stacks.integral_closed_substack.to_stack"]
def ClosedSubstack.toStack {Z : StackInGroupoids.{u}} (W : ClosedSubstack Z) :
    StackInGroupoids.{u} :=
  let P : Z.toSchPseudofunctor.ObjectProperty := W.objects
  letI : P.IsClosedUnderMapObj := W.isClosedUnderMapObj
  ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P,
    W.isStack⟩

namespace IntegralSubstack


end IntegralSubstack

end HodgeAtoms.Stack
