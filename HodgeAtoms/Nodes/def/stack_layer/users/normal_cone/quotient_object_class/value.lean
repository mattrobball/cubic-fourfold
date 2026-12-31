module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.exists_unique

/-!
# Values of the class of a quotient object

A map from the cokernel of `A ⟶ B` to a sheaf takes the class of an object of `[B/A]` to a section
of that sheaf.
-/

public section

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] {A B H H' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}

/-- The image of the class of a quotient object under a map from the cokernel to a sheaf. -/
noncomputable def quotientObjectValue (γ : cokernel d ⟶ H) (U : C)
    (x : sliceQuotientObjects J A B d U) : H.obj.obj (op U) :=
  γ.hom.app (op U) (quotientObjectClass U x)

/-- The value of a quotient object is the image of its class. -/
theorem quotientObjectValue_eq (γ : cokernel d ⟶ H) (U : C)
    (x : sliceQuotientObjects J A B d U) :
    quotientObjectValue γ U x = γ.hom.app (op U) (quotientObjectClass U x) := by
  rfl

/-- A map of sheaves takes the value of a quotient object under `γ` to its value under the
composite. -/
theorem quotientObjectValue_comp (γ : cokernel d ⟶ H) (δ : H ⟶ H') (U : C)
    (x : sliceQuotientObjects J A B d U) :
    quotientObjectValue (γ ≫ δ) U x = δ.hom.app (op U) (quotientObjectValue γ U x) := by
  rfl

end HodgeAtoms.Stack
