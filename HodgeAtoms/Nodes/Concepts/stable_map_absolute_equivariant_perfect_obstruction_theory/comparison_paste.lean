module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Category
public section
open CategoryTheory
namespace HodgeAtoms
/-- Paste the comparisons for two composites along their common edge. -/
theorem actionSquareComparisonPaste
    {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)
    {U V W Z : C} {u v w z : D}
    (i : U ≅ V) (j : W ≅ Z) (e : U ≅ W) (s : V ≅ Z)
    (a : v ≅ u) (b : z ≅ w) (c : u ≅ w) (t : v ⟶ z)
    (l : v ⟶ H.obj V) (r : z ⟶ H.obj Z)
    (x : u ⟶ H.obj U) (y : w ⟶ H.obj W)
    (hs : i.hom ≫ s.hom = e.hom ≫ j.hom)
    (ht : t = a.hom ≫ c.hom ≫ b.inv)
    (hl : l = a.hom ≫ x ≫ H.map i.hom) (hr : r = b.hom ≫ y ≫ H.map j.hom)
    (he : c.hom ≫ y = x ≫ H.map e.hom) :
    t ≫ r = l ≫ H.map s.hom := by
  rw [ht, hl, hr]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc c.hom, he, Category.assoc, ← H.map_comp, ← H.map_comp, hs]

end HodgeAtoms
