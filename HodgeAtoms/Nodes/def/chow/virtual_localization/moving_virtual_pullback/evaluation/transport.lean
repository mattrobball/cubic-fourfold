module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom

public section
open CategoryTheory
namespace HodgeAtoms.Stack

theorem transport_label_equation {C D : Type*} [Category* C] [Category* D]
    (K : C ⥤ D) {x y x' y' : C} (e : x = x') (e' : y = y')
    {v a : x ⟶ y} {v' a' : x' ⟶ y'} (hv : HEq v v') (ha : HEq a a')
    {z : D} (r : z ⟶ z) (u : z ⟶ K.obj x)
    (h : r ≫ u ≫ K.map v = u ≫ K.map a) :
    r ≫ (u ≫ eqToHom (congrArg K.obj e)) ≫ K.map v' =
      (u ≫ eqToHom (congrArg K.obj e)) ≫ K.map a' := by
  subst x' y'
  rw [← eq_of_heq hv, ← eq_of_heq ha, eqToHom_refl, Category.comp_id]
  exact h

end HodgeAtoms.Stack
