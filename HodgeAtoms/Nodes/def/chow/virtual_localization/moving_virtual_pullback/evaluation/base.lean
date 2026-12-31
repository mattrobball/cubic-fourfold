module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom

public section
open CategoryTheory
namespace HodgeAtoms.Stack

theorem posttransport_map_heq {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {x y y' : C} (u : x ⟶ y) (e : y = y') :
    HEq (F.map (u ≫ eqToHom e)) (F.map u) := by
  subst y'
  rw [eqToHom_refl, Category.comp_id]

end HodgeAtoms.Stack
