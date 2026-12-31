module
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Tactic.Abel

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Finite geometric inverse for a perturbation of fourth power zero. -/
theorem bigJFixed_invert_four {C : Type*} [Category* C] [Preadditive C]
    {S : C} (x : S ⟶ S) (hx : x ≫ x ≫ x ≫ x = 0) : IsIso (𝟙 S + x) := by
  refine ⟨𝟙 S - x + (x ≫ x) - (x ≫ x ≫ x), ?_, ?_⟩ <;>
    simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sub,
      Preadditive.sub_comp, Category.assoc, Category.id_comp, Category.comp_id, hx] <;> abel

end HodgeAtoms.Stack
