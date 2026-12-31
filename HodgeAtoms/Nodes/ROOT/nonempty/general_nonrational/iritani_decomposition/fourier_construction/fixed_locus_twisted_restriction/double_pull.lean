module
public import Mathlib.CategoryTheory.Whiskering
public section
open CategoryTheory
namespace HodgeAtoms

/-- Comparing two successive changes of test with their composite
commutes with transport of an arbitrary chart isomorphism. -/
theorem bigJFixed_double_pull {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {A B : C} {L M : D} {X Y : E}
    (P : C ⥤ D) (Q : D ⥤ E) (R : C ⥤ E)
    (c : R ≅ P ⋙ Q) (p : L ≅ P.obj A) (q : M ≅ P.obj B)
    (a : X ≅ R.obj A) (b : Y ≅ R.obj B)
    (u : X ≅ Q.obj L) (v : Y ≅ Q.obj M)
    (ha : a.hom ≫ c.hom.app A = u.hom ≫ Q.map p.hom)
    (hb : b.hom ≫ c.hom.app B = v.hom ≫ Q.map q.hom)
    (e : A ≅ B) :
    (a ≪≫ R.mapIso e ≪≫ b.symm).hom ≫ v.hom =
      u.hom ≫ Q.map (p ≪≫ P.mapIso e ≪≫ q.symm).hom := by
  apply (cancel_mono (Q.map q.hom)).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← hb, Iso.inv_hom_id_assoc, c.hom.naturality, ← Category.assoc, ha,
    ← Q.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp, Functor.comp_map]
end HodgeAtoms
