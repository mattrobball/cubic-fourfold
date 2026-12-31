module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- A transported projection can be checked after a faithful chart
restriction, using the compatibility of both comparisons on singles. -/
theorem markedFaithfulProjection
    {A B C D E H : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* E] [Category* H]
    (a : A ⥤ D) (b : B ⥤ E) (c : C ⥤ H)
    (L P : A ⥤ B) (M : A ⥤ C) (N : B ⥤ C)
    (U V : D ⥤ E) (F : D ⥤ H) (G : E ⥤ H) [G.Faithful]
    (β : L ≅ P) (δ : U ≅ V) (d : M ≅ P ⋙ N) (t : F ≅ V ⋙ G)
    (m : a ⋙ F ≅ M ⋙ c) (n : b ⋙ G ≅ N ⋙ c) (v : a ⋙ V ≅ P ⋙ b)
    {X : D} {Y : E} {Z : A} {W : B}
    (x : X ⟶ a.obj Z) (y : Y ⟶ b.obj W) (p : U.obj X ⟶ Y)
    (r : L.obj Z ⟶ W) (s : U.obj (a.obj Z) ⟶ b.obj (L.obj Z))
    (ht : t.hom.app (a.obj Z) ≫ G.map (v.hom.app Z) ≫ n.hom.app (P.obj Z) =
      m.hom.app Z ≫ c.map (d.hom.app Z))
    (hs : δ.hom.app (a.obj Z) ≫ v.hom.app Z = s ≫ b.map (β.hom.app Z))
    (hx : F.map x ≫ m.hom.app Z ≫ c.map (d.hom.app Z ≫ N.map (β.inv.app Z ≫ r)) =
      t.hom.app X ≫ G.map (δ.inv.app X ≫ p) ≫ G.map y ≫ n.hom.app W) :
    U.map x ≫ s ≫ b.map r = p ≫ y := by
  have h : v.hom.app Z ≫ b.map (β.inv.app Z ≫ r) =
      δ.inv.app (a.obj Z) ≫ s ≫ b.map r := by
    apply (cancel_epi (δ.hom.app (a.obj Z))).mp
    rw [Iso.hom_inv_id_app_assoc]
    rw [← Category.assoc, hs, Category.assoc, ← b.map_comp]
    simp
  rw [c.map_comp, ← Category.assoc (m.hom.app Z), ← ht] at hx
  simp only [Category.assoc] at hx
  rw [← Category.assoc (F.map x), t.hom.naturality x, Functor.comp_map, Category.assoc] at hx
  have hn := n.hom.naturality (β.inv.app Z ≫ r)
  simp only [Functor.comp_map] at hn
  rw [← hn, ← Category.assoc (G.map (v.hom.app Z)), ← G.map_comp, h] at hx
  have hd := δ.inv.naturality x
  simp only [G.map_comp, Category.assoc] at hx
  rw [← Category.assoc (G.map (V.map x)), ← G.map_comp, hd, G.map_comp, Category.assoc] at hx
  have hh := (cancel_epi (t.hom.app X)).mp hx
  have hh' := (cancel_epi (G.map (δ.inv.app X))).mp hh
  apply G.map_injective
  apply (cancel_mono (n.hom.app W)).mp
  simpa only [Functor.map_comp, Category.assoc] using hh'

end HodgeAtoms.Stack
