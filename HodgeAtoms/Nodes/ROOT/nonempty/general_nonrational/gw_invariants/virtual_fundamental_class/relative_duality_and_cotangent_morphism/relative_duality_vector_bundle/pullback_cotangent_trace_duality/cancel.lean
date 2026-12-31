module

public import Mathlib.CategoryTheory.Monoidal.Category

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Cancel a transported right tensor of an isomorphism from a composite. -/
theorem isIso_of_map_whiskerRight_comp {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] (G : C ⥤ D) {A B : C} (f : A ⟶ B) (H : C)
    {Z : D} (g : G.obj (B ⊗ H) ⟶ Z) (hf : IsIso f)
    (h : IsIso (G.map (f ▷ H) ≫ g)) : IsIso g := by
  exact IsIso.of_isIso_comp_left (G.map (f ▷ H)) g

end HodgeAtoms
