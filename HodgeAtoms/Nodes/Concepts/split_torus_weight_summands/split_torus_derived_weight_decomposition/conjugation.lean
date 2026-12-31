module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public section
open CategoryTheory
namespace HodgeAtoms

/-- Recover the intertwining equality from its conjugated form. -/
theorem comparison_conjugation {C : Type*} [Category* C] {X Y M : C}
    (A : X ≅ Y) (c : X ⟶ M) [IsIso c] (β : Y ⟶ Y) (α : M ⟶ M)
    (h : A.hom ≫ β ≫ A.inv ≫ c = c ≫ α) :
    A.hom ≫ β = c ≫ α ≫ inv c ≫ A.hom := by
  rw [← Category.assoc c, ← h]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, A.inv_hom_id, Category.comp_id]

end HodgeAtoms
