module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public section
open CategoryTheory

namespace HodgeAtoms.Stack

/-- Transfer a square between two pullback paths across the comparisons at each
edge, then postcompose with a map natural under the last pullback. -/
theorem pullbackPath_naturality {B C D : Type*} [Category* B] [Category* C] [Category* D]
    (F : B ⥤ D) (G : C ⥤ D)
    {b b' b₀ : B} {c c' c₀ c₁ c₂ : C} {x y z : D}
    (a : b ⟶ b') (v : c ⟶ c') (r : b₀ ≅ b') (s : c₀ ≅ c') (u : c₂ ≅ c₁)
    (i : x ≅ F.obj b₀) (j : y ≅ G.obj c₀) (k : z ≅ G.obj c₁)
    (p : F.obj b ⟶ G.obj c) (p' : F.obj b' ⟶ G.obj c') (m : x ⟶ y)
    (n : c₀ ⟶ c₁) (w : y ⟶ z)
    (hp : F.map a ≫ p' = p ≫ G.map v)
    (hm : m ≫ j.hom ≫ G.map s.hom = i.hom ≫ F.map r.hom ≫ p')
    (hn : w ≫ k.hom = j.hom ≫ G.map n) :
    p ≫ G.map (v ≫ s.inv ≫ n ≫ u.inv) ≫ G.map u.hom ≫ k.inv =
      F.map (a ≫ r.inv) ≫ i.inv ≫ m ≫ w := by
  have hh : i.inv ≫ m ≫ j.hom = F.map r.hom ≫ p' ≫ G.map s.inv := by
    rw [Iso.inv_comp_eq]
    rw [← reassoc_of% hm, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  apply (cancel_mono k.hom).1
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id, hn]
  rw [← G.map_comp u.inv u.hom, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id, reassoc_of% hh, ← Category.assoc (F.map r.inv), ← F.map_comp r.inv r.hom, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% hp]

end HodgeAtoms.Stack
