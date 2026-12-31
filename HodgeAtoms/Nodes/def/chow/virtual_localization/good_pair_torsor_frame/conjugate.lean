module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public section

open CategoryTheory

namespace HodgeAtoms

/-- Naturality after pullback survives transport by arbitrary choices of isomorphisms. -/
theorem conjugate_natural_after_pullback {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F G : C ⥤ D) (H : D ⥤ E) {X Y X' Y' : C}
    (j : X ≅ X') (k : Y ≅ Y') (s : F.obj X ≅ G.obj X) (t : F.obj Y ≅ G.obj Y)
    (f : X' ⟶ Y')
    (h : ∀ w : X ⟶ Y, H.map (F.map w ≫ t.hom) = H.map (s.hom ≫ G.map w)) :
    H.map (F.map f ≫ ((F.mapIso k).symm ≪≫ t ≪≫ G.mapIso k).hom) =
      H.map (((F.mapIso j).symm ≪≫ s ≪≫ G.mapIso j).hom ≫ G.map f) := by
  have e := congrArg (fun u => H.map (F.map j.inv) ≫ u ≫ H.map (G.map k.hom))
    (h (j.hom ≫ f ≫ k.inv))
  simp only [← H.map_comp, F.map_comp, G.map_comp, Category.assoc] at e
  rw [← F.map_comp_assoc, j.inv_hom_id, F.map_id, Category.id_comp,
    ← G.map_comp k.inv k.hom, k.inv_hom_id, G.map_id, Category.comp_id] at e
  simpa only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom,
    Category.assoc] using e

end HodgeAtoms
