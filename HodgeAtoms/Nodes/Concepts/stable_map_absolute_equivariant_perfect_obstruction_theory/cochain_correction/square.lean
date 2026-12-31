module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EpiMono

public section
open CategoryTheory

namespace HodgeAtoms

variable {C D : Type*} [Category* C] [Category* D] (P A : C ⥤ D) {M N R : C}
  {x : P.obj M ⟶ A.obj M} {y : P.obj N ⟶ A.obj N} {z : P.obj R ⟶ A.obj R}

/-- Maps respecting given comparisons between two functors compose. -/
theorem linearSquare_comp {f : M ⟶ N} {g : N ⟶ R} (hf : P.map f ≫ y = x ≫ A.map f)
    (hg : P.map g ≫ z = y ≫ A.map g) : P.map (f ≫ g) ≫ z = x ≫ A.map (f ≫ g) := by
  rw [P.map_comp, A.map_comp, Category.assoc, hg, reassoc_of% hf]

/-- The inverse of an isomorphism respecting given comparisons respects them. -/
theorem linearSquare_inv (e : M ≅ N) (h : P.map e.hom ≫ y = x ≫ A.map e.hom) :
    P.map e.inv ≫ x = y ≫ A.map e.inv := by
  rw [← cancel_mono (A.map e.hom), Category.assoc, Category.assoc, ← h, ← P.map_comp_assoc,
    ← A.map_comp, Iso.inv_hom_id, P.map_id, A.map_id, Category.id_comp, Category.comp_id]

/-- A map respects given comparisons if its composite with an injection respecting them does. -/
theorem linearSquare_of_mono (f : M ⟶ N) (g : N ⟶ R) [Mono (A.map g)]
    (hg : P.map g ≫ z = y ≫ A.map g) (h : P.map (f ≫ g) ≫ z = x ≫ A.map (f ≫ g)) :
    P.map f ≫ y = x ≫ A.map f := by
  rw [← cancel_mono (A.map g), Category.assoc, ← hg, ← P.map_comp_assoc, h, A.map_comp,
    Category.assoc]

/-- A map respects given comparisons if its composite with a surjection respecting them does. -/
theorem linearSquare_of_epi (f : M ⟶ N) (g : N ⟶ R) [Epi (P.map f)]
    (hf : P.map f ≫ y = x ≫ A.map f) (h : P.map (f ≫ g) ≫ z = x ≫ A.map (f ≫ g)) :
    P.map g ≫ z = y ≫ A.map g := by
  rw [← cancel_epi (P.map f), ← P.map_comp_assoc, h, A.map_comp, reassoc_of% hf]

end HodgeAtoms
