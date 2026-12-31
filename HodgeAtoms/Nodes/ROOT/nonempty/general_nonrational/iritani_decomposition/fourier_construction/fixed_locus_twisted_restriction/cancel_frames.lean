module
public import Mathlib.CategoryTheory.Iso
public section
open CategoryTheory
namespace HodgeAtoms

/-- If two lines have the same transition in normalized frames, their
framewise comparison is compatible with the descent cells. -/
theorem bigJFixed_cancel_frames {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (P : C ⥤ E) (Q : D ⥤ E) {I : E} {J L M : C} {K N T : D}
    (p : I ≅ P.obj J) (q : I ≅ Q.obj K)
    (l : J ≅ L) (m : J ≅ M) (n : K ≅ N) (t : K ≅ T)
    {A B U V : E} (a : A ≅ P.obj L) (b : B ≅ P.obj M)
    (u : U ≅ Q.obj N) (v : V ≅ Q.obj T) (α : A ≅ U) (β : B ≅ V)
    (d : I ⟶ I)
    (hl : q.hom ≫ Q.map n.hom =
      d ≫ p.hom ≫ P.map l.hom ≫ a.inv ≫ α.hom ≫ u.hom)
    (hm : (q ≪≫ Q.mapIso t ≪≫ v.symm).hom =
      d ≫ (p ≪≫ P.mapIso m ≪≫ b.symm).hom ≫ β.hom) :
    (a ≪≫ P.mapIso (l.symm ≪≫ m) ≪≫ b.symm) ≪≫ β =
      α ≪≫ (u ≪≫ Q.mapIso (n.symm ≪≫ t) ≪≫ v.symm) := by
  apply Iso.ext
  apply (cancel_epi α.inv).mp
  apply (cancel_epi u.inv).mp
  apply (cancel_epi (Q.map n.hom)).mp
  apply (cancel_epi q.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc, Iso.inv_hom_id_assoc] at hm ⊢
  rw [← Category.assoc,hl]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (P.map l.hom), ← P.map_comp, l.hom_inv_id, P.map_id, Category.id_comp,
    ← Category.assoc (Q.map n.hom), ← Q.map_comp, n.hom_inv_id, Q.map_id, Category.id_comp]
  exact hm.symm
end HodgeAtoms
