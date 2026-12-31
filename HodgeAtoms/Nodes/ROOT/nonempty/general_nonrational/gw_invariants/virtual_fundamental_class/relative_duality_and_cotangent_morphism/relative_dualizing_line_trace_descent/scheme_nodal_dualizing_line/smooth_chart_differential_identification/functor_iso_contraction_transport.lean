module
public import Mathlib.CategoryTheory.Iso
public section
open CategoryTheory
universe u v
namespace HodgeAtoms
theorem functor_iso_contraction_transport {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D] (G : C ⥤ D)
    {X Y Z T : C} {X' Z' Y' T' : D}
    (a : X ≅ Y) (s : X ≅ Z) (q : Z ≅ T)
    (cx : X' ≅ G.obj X) (cz : Z' ≅ G.obj Z)
    (ey : G.obj Y ≅ Y') (et : G.obj T ≅ T') :
    (cx ≪≫ G.mapIso a ≪≫ ey).inv ≫ (cx ≪≫ G.mapIso s ≪≫ cz.symm).hom ≫
        (cz ≪≫ G.mapIso q ≪≫ et).hom =
      ey.inv ≫ G.map (a.inv ≫ s.hom ≫ q.hom) ≫ et.hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc]
end HodgeAtoms
