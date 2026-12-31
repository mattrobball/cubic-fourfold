module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Paste the chart triangle with the two intrinsic projection formulas
and the equality of the conormal endpoints. -/
theorem markedEndpointPasting
    {A B C D E : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Category* E]
    (L : A ⥤ C) (R : B ⥤ D) (F : C ⥤ E) (G : D ⥤ E) (l : A ⥤ E) (k : B ⥤ E)
    (c : l ≅ L ⋙ F) (e : k ≅ R ⋙ G)
    {X Y : A} {X' Y' Z' : B} {M : C} {N : D} {S T U : E}
    (d : X ⟶ Y) (d' : X' ⟶ Y') (x : L.obj Y ⟶ M) (y : R.obj Y' ⟶ N)
    (m : F.obj M ⟶ S) (n : G.obj N ⟶ T) (b : S ⟶ T)
    (u : l.obj Y ⟶ S) (v : k.obj Y' ⟶ T) (w : Z' ⟶ X')
    (a : U ≅ l.obj X) (h : l.obj X ⟶ k.obj Z')
    {V : D} (t : F.obj (L.obj X) ⟶ G.obj V) (p : V ⟶ R.obj Z')
    (hx : F.map x ≫ m = c.inv.app Y ≫ u)
    (hy : G.map y ≫ n = e.inv.app Y' ≫ v)
    (ht : c.hom.app X ≫ t ≫ G.map p = h ≫ e.hom.app Z')
    (he : a.hom ≫ h ≫ k.map w ≫ k.map d' ≫ v = a.hom ≫ l.map d ≫ u ≫ b) :
    F.map (L.map d ≫ x) ≫ m ≫ b =
      t ≫ G.map (p ≫ R.map w) ≫ G.map (R.map d' ≫ y) ≫ n := by
  have hl := c.inv.naturality d
  have hr := e.inv.naturality d'
  have hw := e.hom.naturality w
  simp only [Functor.comp_map] at hl hr hw
  apply (cancel_epi (c.hom.app X)).mp
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hx, hy, reassoc_of% hl, Iso.hom_inv_id_app_assoc,
    reassoc_of% ht, reassoc_of% hr, ← reassoc_of% hw, Iso.hom_inv_id_app_assoc]
  exact ((cancel_epi a.hom).mp he).symm

end HodgeAtoms.Stack
