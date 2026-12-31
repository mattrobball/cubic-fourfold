module
public import Mathlib.CategoryTheory.Triangulated.Adjunction

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Detect shift compatibility on a family of representatives where a comparison is invertible. -/
theorem bigJFixed_shift_detect {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
    (Q : C ⥤ D) (F G : D ⥤ E) (A : C ⥤ E)
    [Q.CommShift ℤ] [F.CommShift ℤ] [G.CommShift ℤ] [A.CommShift ℤ]
    (t : F ⟶ G) (u : Q ⋙ G ⟶ A) (v : Q ⋙ F ⟶ A)
    [NatTrans.CommShift u ℤ] [NatTrans.CommShift v ℤ]
    (ht : ∀ X, t.app (Q.obj X) ≫ u.app X = v.app X)
    (h : ∀ Y, ∃ X, Nonempty (Q.obj X ≅ Y) ∧ IsIso (u.app X)) :
    NatTrans.CommShift t ℤ := by
  have hd : NatTrans.CommShift (Functor.whiskerLeft Q t ≫ u) ℤ := by
    have he : Functor.whiskerLeft Q t ≫ u = v := by ext X; exact ht X
    rw [he]
    infer_instance
  refine ⟨fun n => ?_⟩
  apply NatTrans.ext
  funext Y
  obtain ⟨X,⟨e⟩,hi⟩ := h Y
  let l := (F.commShiftIso n).hom ≫ Functor.whiskerRight t (shiftFunctor E n)
  let r := Functor.whiskerLeft (shiftFunctor D n) t ≫ (G.commShiftIso n).hom
  have eq : l.app (Q.obj X) = r.app (Q.obj X) := by
    apply (cancel_mono ((shiftFunctor E n).map (u.app X))).mp
    apply (cancel_epi (F.map ((Q.commShiftIso n).hom.app X))).mp
    have hc := NatTrans.shift_app_comm (Functor.whiskerLeft Q t ≫ u) n X
    simp only [l, r, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app, Functor.map_comp, Category.assoc] at hc ⊢
    rw [hc, ← NatTrans.shift_app_comm u, Functor.commShiftIso_comp_hom_app,
      Category.assoc, ← t.naturality_assoc]
  apply (cancel_epi ((shiftFunctor D n ⋙ F).map e.hom)).mp
  change _ ≫ l.app Y = _ ≫ r.app Y
  rw [l.naturality, r.naturality, eq]

end HodgeAtoms.Stack
