module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-! # Closed immersions of stacks

A morphism of stacks in groupoids over schemes is a closed immersion when it is representable by
algebraic spaces and, for every scheme `T` and every morphism `h_T ⟶ Y`, the projection
`X ×_Y h_T ⟶ h_T` is a closed immersion: it is representable by schemes and its base change along
every morphism from a representable presheaf is a closed immersion of schemes (Stacks Project,
tags 04XB and 04YK, property "closed immersion"). Beside `def.stack_layer.separated_space_hom`,
which uses the same property of morphisms to representable presheaves for diagonals.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism `i : X ⟶ Y` of stacks in groupoids over schemes is a closed immersion: it is
representable by algebraic spaces, and for every scheme `T` and every `t : h_T ⟶ Y` the projection
`X ×_Y h_T ⟶ h_T` of a representing algebraic space is representable by schemes with closed
immersions of schemes as base changes along every morphism from a representable presheaf. -/
@[blueprint "def.chow.stack_closed_immersion"]
def IsClosedImmersion {X Y : StackInGroupoids.{u}} (i : StackInGroupoids.Hom X Y) : Prop :=
  IsRepresentableWith
    (fun _ _ q => MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q) i

end HodgeAtoms.Stack
