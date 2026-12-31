module
public import TauCeti.CategoryTheory.Triangulated.Biproduct

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Preserve the complement object when changing to a retract whose
projection is invertible on the first summand. -/
theorem bigJFixed_complement_change {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {X Y T M : C} (j : X ⊞ M ≅ T) (P : Retract Y T)
    (h : IsIso (biprod.inl ≫ j.hom ≫ P.r)) :
    ∃ k : Y ⊞ M ≅ T, biprod.inl ≫ k.hom = P.i ∧ k.inv ≫ biprod.fst = P.r := by
  let e := j.symm ≪≫ biprod.mapIso (asIso (biprod.inl ≫ j.hom ≫ P.r)) (Iso.refl M) ≪≫
    Biprod.unipotentLower (biprod.inr ≫ j.hom ≫ P.r)
  have he : e.hom ≫ biprod.fst = P.r := by
    rw [← cancel_epi j.hom]
    apply biprod.hom_ext' <;> simp [e,Biprod.ofComponents]
  let d := Biprod.unipotentUpper (P.i ≫ e.hom ≫ biprod.snd)
  refine ⟨d ≪≫ e.symm,?_,?_⟩
  · rw [← cancel_mono e.hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      e.inv_hom_id, Category.comp_id]
    apply biprod.hom_ext <;> simp [d,Biprod.ofComponents,he]
  · have hd : d.inv ≫ biprod.fst = biprod.fst := by
      apply biprod.hom_ext' <;> simp [d,Biprod.ofComponents]
    rw [Iso.trans_inv, Iso.symm_inv, Category.assoc, hd, he]

end HodgeAtoms.Stack
