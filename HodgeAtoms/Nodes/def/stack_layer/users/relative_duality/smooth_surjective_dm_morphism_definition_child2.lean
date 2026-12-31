module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack

/-! # Maps from schemes to Deligne–Mumford stacks are representable

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…smooth_surjective_dm_morphism_definition.child2` (stated there over `Spec ℂ` at universe 0).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every morphism of stacks `h_U ⟶ X` from the stack of a scheme `U` to a Deligne–Mumford
stack `X` is representable by algebraic spaces, because the diagonal of the algebraic stack `X`
is. -/
@[blueprint "def.stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2"]
theorem scheme_to_DMStack_representable {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : Scheme.{u}) (f : StackInGroupoids.Hom (schemeStack U) X) :
    IsRepresentableWith (fun _ _ _ => True) f :=
  hX.isAlgebraicStack.diagonal U f

end HodgeAtoms.Stack
