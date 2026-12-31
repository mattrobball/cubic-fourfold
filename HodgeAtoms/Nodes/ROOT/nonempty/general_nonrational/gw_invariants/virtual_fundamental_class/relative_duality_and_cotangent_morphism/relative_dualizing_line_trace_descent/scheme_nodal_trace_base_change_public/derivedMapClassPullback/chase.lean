module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso

public section
open CategoryTheory
namespace HodgeAtoms

/-- Evaluation at a compatible section commutes with a comparison of functors. -/
theorem derivedMapClass_chase
    {C C' D D' A A' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
    [Category* A] [Category* A']
    (F : C ⥤ D) (G : C' ⥤ D') (L : C ⥤ C') (B : D ⥤ D') (η : F ⋙ B ⟶ L ⋙ G)
    (S : A ⥤ D) (S' : A' ⥤ D') (p : A ⥤ A') (α : S ⋙ B ≅ p ⋙ S')
    {X Y : C} {X' Y' : C'} (e : L.obj X ≅ X') (x : X ⟶ Y) (t : L.obj Y ⟶ Y')
    {Z U : A} {Z' U' : A'} (u : Z ⟶ U) (u' : Z' ⟶ U') (z : Z' ⟶ p.obj Z) (a : p.obj U ⟶ U')
    (hu : u' = z ≫ p.map u ≫ a)
    (b : F.obj X ≅ S.obj U) (b' : G.obj X' ≅ S'.obj U')
    {V : D} {V' W' R : D'} (v : F.obj Y ⟶ V) (v' : G.obj Y' ⟶ V')
    (q : B.obj V ⟶ W') (d : W' ⟶ V') (s : V' ⟶ R)
    (hX : η.app X ≫ G.map e.hom ≫ b'.hom = B.map b.hom ≫ α.hom.app U ≫ S'.map a)
    (hY : η.app Y ≫ G.map t ≫ v' = B.map v ≫ q ≫ d) :
    S'.map u' ≫ b'.inv ≫ G.map (e.inv ≫ L.map x ≫ t) ≫ v' ≫ s =
      S'.map z ≫ α.inv.app Z ≫ B.map (S.map u ≫ b.inv ≫ F.map x ≫ v) ≫ q ≫ d ≫ s := by
  have hn : B.map (S.map u) ≫ α.hom.app U = α.hom.app Z ≫ S'.map (p.map u) :=
    α.hom.naturality u
  have hl : S'.map z ≫ α.inv.app Z ≫ B.map (S.map u) ≫ B.map b.inv ≫ η.app X =
      S'.map u' ≫ b'.inv ≫ G.map e.inv := by
    apply (cancel_mono (G.map e.hom ≫ b'.hom)).mp
    simp only [Category.assoc, hX, ← Functor.map_comp_assoc, b.inv_hom_id, e.inv_hom_id,
      Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (B.map (S.map u)), hn, Category.assoc, ← Category.assoc (α.inv.app Z),
      Iso.inv_hom_id_app, Category.id_comp,
      hu, Functor.map_comp, Functor.map_comp]
  have hn' : B.map (F.map x) ≫ η.app Y = η.app X ≫ G.map (L.map x) := η.naturality x
  have hy := congrArg (fun f => f ≫ s) hY
  simp only [Category.assoc] at hy
  simp only [Functor.map_comp, Category.assoc]
  rw [← hy, ← Category.assoc (B.map (F.map x)), hn']
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ G.map (L.map x) ≫ G.map t ≫ v' ≫ s) hl.symm

end HodgeAtoms
