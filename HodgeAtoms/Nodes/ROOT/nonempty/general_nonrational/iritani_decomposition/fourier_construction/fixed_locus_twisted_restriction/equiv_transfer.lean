module
public import Mathlib.CategoryTheory.Iso
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Transport an intertwining equation along the inverse comparison of a resolution. -/
theorem bigJFixed_equiv_transfer {C D : Type*} [Category* C] [Category* D] (F G : C ⥤ D)
    {A B L : C} (e : A ≅ B) (φ : B ⟶ L) (f : A ⟶ L)
    (a : F.obj A ⟶ G.obj A) (b : F.obj B ⟶ G.obj B) (l : F.obj L ⟶ G.obj L)
    (hf : e.hom ≫ φ = f) (he : F.map e.inv ≫ a = b ≫ G.map e.inv)
    (h : F.map φ ≫ l = b ≫ G.map φ) :
    F.map f ≫ l = a ≫ G.map f := by
  have h₁ : F.map e.hom ≫ b = a ≫ G.map e.hom := by
    rw [← cancel_mono (G.map e.inv), Category.assoc, ← he, ← Category.assoc,
      ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.assoc, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [← hf, Functor.map_comp, Functor.map_comp, Category.assoc, h, ← Category.assoc, h₁, Category.assoc]
end HodgeAtoms.Stack
