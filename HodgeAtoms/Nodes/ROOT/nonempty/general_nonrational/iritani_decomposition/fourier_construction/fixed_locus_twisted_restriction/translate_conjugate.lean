module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_arrows
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Transport a comparison through a pair of factored identifications. -/
theorem bigJFixed_translate_conjugate {C D : Type*} [Category* C] [Category* D]
    (H : C ⥤ D) {X Y Z : C} {u v W : D}
    (d : u ≅ v) (a : X ≅ Y) (e : u ≅ H.obj X) (f : v ≅ H.obj Y)
    (c : W ≅ H.obj Z) (m : X ≅ Z) (n : Y ≅ Z) (p : u ≅ W) (r : v ≅ W)
    (he : p.hom = e.hom ≫ H.map m.hom ≫ c.inv)
    (hf : r.hom = f.hom ≫ H.map n.hom ≫ c.inv)
    (hd : d.hom ≫ f.hom = e.hom ≫ H.map a.hom) :
    p.inv ≫ d.hom ≫ r.hom = c.hom ≫ H.map (m.inv ≫ a.hom ≫ n.hom) ≫ c.inv := by
  apply (cancel_epi p.hom).mp
  rw [Iso.hom_inv_id_assoc, he, hf, ← Category.assoc d.hom, hd]
  simp only [H.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (H.map m.hom), ← H.map_comp, Iso.hom_inv_id, H.map_id, Category.id_comp]
end HodgeAtoms.Stack
