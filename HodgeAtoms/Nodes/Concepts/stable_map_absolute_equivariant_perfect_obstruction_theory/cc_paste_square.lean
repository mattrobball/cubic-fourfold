module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Homology.DerivedCategory.MateDerivedCategory
public noncomputable section
open CategoryTheory
namespace HodgeAtoms
local notation "ccShape" => ComplexShape.up ℤ


/-- Paste localized squares across comparison arrows for composites. -/
theorem cochainSquarePaste {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)
    {U V W Z : C} {u v w z : D}
    (i : U ⟶ V) (j : W ⟶ Z) (e : U ⟶ W) (s : V ⟶ Z)
    (a : u ≅ v) (b : w ≅ z) (c : u ⟶ w) (t : v ⟶ z)
    (l : v ⟶ H.obj V) (r : z ⟶ H.obj Z)
    (x : u ⟶ H.obj U) (y : w ⟶ H.obj W)
    (hs : i ≫ s = e ≫ j) (ht : a.hom ≫ t = c ≫ b.hom)
    (hl : a.hom ≫ l = x ≫ H.map i) (hr : b.hom ≫ r = y ≫ H.map j)
    (he : c ≫ y = x ≫ H.map e) :
    t ≫ r = l ≫ H.map s := by
  apply (cancel_epi a.hom).mp
  rw [← Category.assoc, ht, Category.assoc, hr, ← Category.assoc, he, Category.assoc,
    ← Category.assoc a.hom, hl, Category.assoc, ← H.map_comp, ← H.map_comp, hs]

end HodgeAtoms
