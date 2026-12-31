module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public section

open CategoryTheory

namespace HodgeAtoms

/-- Transport invariance through two intertwining squares and a final coefficient map. -/
theorem fixedComposite_of_intertwining
    {C : Type*} [Category C] {A B D E F : C}
    (y : A ⟶ A) (z : B ⟶ B) (v : D ⟶ D) (η : A ⟶ B) (e : D ≅ B)
    (t : D ⟶ E) (p : E ⟶ F) (s : A ⟶ F)
    (hη : η ≫ z = y ≫ η) (hn : e.hom ≫ z = v ≫ e.hom)
    (ht : v ≫ t = t) (he : η ≫ e.inv ≫ t ≫ p = s) :
    y ≫ s = s := by
  have hz : z ≫ e.inv = e.inv ≫ v := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc e.hom z, hn, Category.assoc, e.hom_inv_id, Category.comp_id,
      e.hom_inv_id_assoc]
  rw [← he, ← Category.assoc y, ← hη, Category.assoc η z, ← Category.assoc z, hz,
    Category.assoc e.inv v, ← Category.assoc v, ht]

end HodgeAtoms
