module
public import Mathlib.CategoryTheory.Iso
public section
open CategoryTheory
universe u v
namespace HodgeAtoms
theorem iso_contraction_compare {C : Type u} [Category.{v} C]
    {X Y A B Q R : C} (a : X ≅ A) (b : Y ≅ B) (d : A ≅ B)
    (s : X ≅ Q) (t : Y ≅ Q) (q : Q ≅ R) (o : B ⟶ R)
    (ha : a.inv ≫ s.hom ≫ q.hom = d.hom ≫ o)
    (hb : b.inv ≫ t.hom ≫ q.hom = o) :
    a ≪≫ d ≪≫ b.symm = s ≪≫ t.symm := by
  apply Iso.ext
  apply (cancel_mono t.hom).1
  apply (cancel_epi a.inv).1
  apply (cancel_mono q.hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [hb]
  exact ha.symm
end HodgeAtoms
