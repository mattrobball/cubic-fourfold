module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack

/-! # Stacks over a scheme

A stack over a scheme `S` (any scheme, any universe), bundled: a TauCeti stack in groupoids with
a morphism to the stack `h_S` of `S`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A stack over a scheme `S`: a stack in groupoids `X` on all schemes together with a morphism
of stacks `X ⟶ h_S` (its structure map). -/
@[blueprint "def.stack_layer.stack_over"]
structure StackOver (S : Scheme.{u}) where
  /-- The underlying stack in groupoids. -/
  X : StackInGroupoids.{u}
  /-- The structure morphism to the stack of `S`. -/
  toBase : StackInGroupoids.Hom X (schemeStack S)

end HodgeAtoms.Stack
