module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Category.Basic
public section
open CategoryTheory
namespace HodgeAtoms

/-- Compose the first two intertwining squares at a common vertex. -/
theorem transitionPairCompose {C : Type*} [Category* C]
    {a b u v A B U V : C} {i : b ⟶ a} {j : v ⟶ u} {x : B ⟶ A} {z : V ⟶ U}
    {f : a ⟶ A} {g : b ⟶ B} {p : u ⟶ U} {q : v ⟶ V}
    {h : b ⟶ u} {h' : u ⟶ b} {β : U ⟶ B}
    (hi : i ≫ f = g ≫ x) (hj : j ≫ p = q ≫ z)
    (hg : g = h ≫ p ≫ β) (hh : h' ≫ h = 𝟙 _) :
    j ≫ h' ≫ i ≫ f = q ≫ z ≫ β ≫ x := by
  rw [hi, hg, Category.assoc, Category.assoc, ← Category.assoc h', hh, Category.id_comp,
    ← Category.assoc j, hj, Category.assoc]

end HodgeAtoms
