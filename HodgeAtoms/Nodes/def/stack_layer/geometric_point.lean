module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Geometric points of a stack

A geometric point of a stack in groupoids `X` over all schemes (any universe, no base): an
algebraically closed field `K` and a morphism of stacks `h_{Spec K} ⟶ X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A geometric point of a stack in groupoids `X` over schemes: an algebraically closed field `K`
(in the universe of the schemes) and a morphism of stacks `h_{Spec K} ⟶ X`. -/
@[blueprint "def.stack_layer.geometric_point"]
structure GeometricPoint (X : StackInGroupoids.{u}) where
  /-- The field of the point. -/
  K : Type u
  /-- `K` is a field. -/
  [instField : Field K]
  /-- `K` is algebraically closed. -/
  [instIsAlgClosed : IsAlgClosed K]
  /-- The point: a morphism of stacks from `h_{Spec K}` to `X`. -/
  point : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) X

attribute [instance] GeometricPoint.instField GeometricPoint.instIsAlgClosed

end HodgeAtoms.Stack
