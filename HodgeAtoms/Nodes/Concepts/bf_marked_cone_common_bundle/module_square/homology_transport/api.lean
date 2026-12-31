module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Paste the projected section identity with the square comparing homology
and restriction. The two horizontal comparisons act on local and global objects. -/
theorem markedHomologyTransport
    {A B C D A₀ B₀ C₀ D₀ : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* A₀] [Category* B₀] [Category* C₀] [Category* D₀]
    (F : A ⥤ B) (K : B ⥤ D) (G : A ⥤ C) (L : C ⥤ D)
    (F₀ : A₀ ⥤ B₀) (K₀ : B₀ ⥤ D₀) (G₀ : A₀ ⥤ C₀) (L₀ : C₀ ⥤ D₀)
    (H : A ⥤ A₀) (P : B ⥤ B₀) (Q : C ⥤ C₀) (R : D ⥤ D₀)
    (a : F ⋙ P ≅ H ⋙ F₀) (b : K ⋙ R ≅ P ⋙ K₀)
    (c : G ⋙ Q ≅ H ⋙ G₀) (d : L ⋙ R ≅ Q ⋙ L₀)
    (J : F ⋙ K ≅ G ⋙ L) (J₀ : F₀ ⋙ K₀ ≅ G₀ ⋙ L₀)
    {T : A} {T' : C} {X : B} {Y : D} {U : B₀} {V : D₀}
    (u : X ⟶ F.obj T) (v : Y ⟶ L.obj T') (t : K.obj X ⟶ Y)
    (i : G.obj T ⟶ T') (m : K₀.obj U ⟶ V) (x : U ⟶ P.obj X) (y : V ⟶ R.obj Y)
    (hj : R.map (J.hom.app T) ≫ d.hom.app (G.obj T) ≫ L₀.map (c.hom.app T) =
      b.hom.app (F.obj T) ≫ K₀.map (a.hom.app T) ≫ J₀.hom.app (H.obj T))
    (ht : t ≫ v = K.map u ≫ J.hom.app T ≫ L.map i)
    (hx : K₀.map x ≫ b.inv.app X ≫ R.map t = m ≫ y) :
    K₀.map (x ≫ P.map u ≫ a.hom.app T) ≫ J₀.hom.app (H.obj T) ≫
        L₀.map (c.inv.app T ≫ Q.map i) =
      m ≫ y ≫ R.map v ≫ d.hom.app T' := by
  have h := b.inv.naturality u
  have h' := d.hom.naturality i
  dsimp only [Functor.comp_map] at h h'
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc m, ← hx, Category.assoc, Category.assoc, ← R.map_comp_assoc, ht,
    R.map_comp, R.map_comp, Category.assoc, Category.assoc, h',
    ← Category.assoc (b.inv.app X), ← h, Category.assoc]
  have hj' := congrArg (fun k => b.inv.app (F.obj T) ≫ k) hj
  rw [Iso.inv_hom_id_app_assoc] at hj'
  rw [L₀.map_comp, ← reassoc_of% hj', ← L₀.map_comp_assoc, Iso.hom_inv_id_app]
  simp only [Functor.comp_obj, Functor.map_id, Category.id_comp]

end HodgeAtoms.Stack
