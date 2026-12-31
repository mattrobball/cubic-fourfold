module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A field point of a pseudofunctor `F` on all schemes: the spectrum of a field `S` and an
object of `F` over `S`. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.stack_field_point"]
structure StackFieldPoint (F : SchPseudofunctor.{u}) where
  /-- The scheme, the spectrum of a field. -/
  S : Scheme.{u}
  /-- `S` is the spectrum of a field. -/
  isSpecOfField : IsSpecOfField S
  /-- The object of `F` over `S`. -/
  x : F.obj ⟨op S⟩

end HodgeAtoms.Stack
