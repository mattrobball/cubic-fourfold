module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A field-valued point of a presheaf of sets `F` on the category of all schemes: a scheme `S`
that is the spectrum of a field, together with an element `x ∈ F(S)`. -/
@[blueprint "def.stack_layer.field_point"]
structure FieldPoint (F : SchemePresheaf.{u}) where
  /-- The scheme `S`, the spectrum of a field. -/
  S : Scheme.{u}
  /-- `S` is the spectrum of a field. -/
  isSpecOfField : IsSpecOfField S
  /-- The element of `F(S)`. -/
  x : F.obj (op S)

end HodgeAtoms.Stack
