module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Reversed associativity of composition in a category. -/
theorem comp_assoc_symm {C : Type*} [Category C] {W X Y Z : C}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    f ≫ (g ≫ h) = (f ≫ g) ≫ h :=
  (Category.assoc f g h).symm

/-- A functor sends a commuting square of morphisms to a commuting square. -/
theorem functor_map_square {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y Z T : C} {a : X ⟶ Y} {φ : Y ⟶ Z} {ψ : X ⟶ T} {b : T ⟶ Z}
    (h : a ≫ φ = ψ ≫ b) :
    F.map a ≫ F.map φ = F.map ψ ≫ F.map b := by
  rw [← F.map_comp, ← F.map_comp, h]

end HodgeAtoms
