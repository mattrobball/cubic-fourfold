module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Category.Basic
public section
open CategoryTheory
namespace HodgeAtoms

/-- Map the expanded cocycle law, grouping the three factors of the composite edge. -/
theorem transitionMapLaw {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B U V W Y Z T : C}
    {x : B ⟶ A} {z : V ⟶ U} {l : Y ⟶ Z} {m : Z ⟶ T} {n : T ⟶ W}
    {α : W ⟶ A} {β : U ⟶ B} {γ : Y ⟶ V}
    (hc : l ≫ m ≫ n ≫ α = (γ ≫ z) ≫ β ≫ x) :
    F.map (l ≫ m ≫ n) ≫ F.map α = F.map γ ≫ F.map z ≫ F.map β ≫ F.map x := by
  simp only [← F.map_comp, Category.assoc]
  rw [Category.assoc] at hc
  rw [hc]
end HodgeAtoms
