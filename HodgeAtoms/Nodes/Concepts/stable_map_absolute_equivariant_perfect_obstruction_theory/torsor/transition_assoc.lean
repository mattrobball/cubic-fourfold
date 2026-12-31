module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public section
open CategoryTheory
namespace HodgeAtoms
/-- Group the first three factors of an intertwining identity into one path. -/
theorem transitionEdge_assoc {C : Type*} [Category* C] {A B D E K : C}
    {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E} {f : E ⟶ K} {g : A ⟶ K}
    (h : a ≫ b ≫ c ≫ f = g) : (a ≫ b ≫ c) ≫ f = g := by
  rw [Category.assoc, Category.assoc, h]
end HodgeAtoms
