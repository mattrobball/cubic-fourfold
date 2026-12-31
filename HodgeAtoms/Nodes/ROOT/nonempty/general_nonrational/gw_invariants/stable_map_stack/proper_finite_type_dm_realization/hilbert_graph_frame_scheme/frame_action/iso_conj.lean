module

public import Mathlib.CategoryTheory.Iso

public section

universe v u

open CategoryTheory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]

/-- Cancelling an isomorphism with its inverse at the end of a composite. -/
theorem iso_trans_cancel_right {F A B E : C} {a : F ≅ A} {b : A ≅ B} {c : F ≅ F} {d : F ≅ E}
    {e : E ≅ B} {e' : B ≅ E} (h : a ≪≫ b = c ≪≫ d ≪≫ e) (h' : e ≪≫ e' = Iso.refl _) :
    a ≪≫ b ≪≫ e' = c ≪≫ d := by
  rw [← Iso.trans_assoc, h, Iso.trans_assoc, Iso.trans_assoc, h', Iso.trans_refl]

/-- Identity isomorphisms on both sides of a frame. -/
theorem iso_trans_refl_comm {F A : C} (a : F ≅ A) {t : A ≅ A} {g : F ≅ F} (ht : t = Iso.refl _)
    (hg : g = Iso.refl _) : a ≪≫ t = g.symm ≪≫ a := by
  rw [ht, hg, Iso.trans_refl, Iso.refl_symm, Iso.refl_trans]

/-- Two successive changes of frame compose to the change by the product. -/
theorem iso_frame_change_comp {F A B E : C} {a : F ≅ A} {b : F ≅ B} {c : F ≅ E} {s : A ≅ B}
    {t : B ≅ E} {g h : F ≅ F} (h1 : a ≪≫ s = g.symm ≪≫ b) (h2 : b ≪≫ t = h.symm ≪≫ c) :
    a ≪≫ s ≪≫ t = (h ≪≫ g).symm ≪≫ c := by
  rw [← Iso.trans_assoc, h1, Iso.trans_assoc, h2, Iso.trans_symm, Iso.trans_assoc]

/-- Conjugation by a frame respects composition. -/
theorem iso_conj_trans {F A : C} (a : F ≅ A) (s t : A ≅ A) :
    a ≪≫ (s ≪≫ t) ≪≫ a.symm = (a ≪≫ s ≪≫ a.symm) ≪≫ a ≪≫ t ≪≫ a.symm := by
  ext
  simp

/-- Conjugation by a frame is injective. -/
theorem iso_trans_eq_of_conj_eq {F A : C} {a : F ≅ A} {s t : A ≅ A}
    (h : a ≪≫ s ≪≫ a.symm = a ≪≫ t ≪≫ a.symm) : a ≪≫ s = a ≪≫ t := by
  have h1 := congrArg (fun k => k ≪≫ a) h
  simpa using h1

/-- If moving the frame by an automorphism is the change by the inverse of `g`, then `g` is the
conjugate of the inverse automorphism. -/
theorem iso_conj_eq_of_frame_change {F A : C} {a : F ≅ A} {t t' : A ≅ A} {g : F ≅ F}
    (h : a ≪≫ t = g.symm ≪≫ a) (h' : t ≪≫ t' = Iso.refl _) : a ≪≫ t' ≪≫ a.symm = g := by
  have h1 : a = g.symm ≪≫ a ≪≫ t' := by
    rw [← Iso.trans_assoc, ← h, Iso.trans_assoc, h', Iso.trans_refl]
  have h2 : g ≪≫ a = a ≪≫ t' := by
    refine (congrArg (fun k => g ≪≫ k) h1).trans ?_
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  rw [← Iso.trans_assoc, ← h2, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- If `g` is the conjugate of an automorphism, then moving the frame by the inverse automorphism is
the change by the inverse of `g`. -/
theorem iso_frame_change_of_conj_eq {F A : C} {a : F ≅ A} {t t' : A ≅ A} {g : F ≅ F}
    (h : g = a ≪≫ t ≪≫ a.symm) (h' : t ≪≫ t' = Iso.refl _) : a ≪≫ t' = g.symm ≪≫ a := by
  have h1 : t' = t.symm := by
    have h2 := congrArg (fun k => t.symm ≪≫ k) h'
    simpa using h2
  subst h
  subst h1
  ext
  simp

/-- Pasting two commuting squares along a common edge. -/
theorem comp_square_paste {A B B' E E' Z Z' : C} {a : A ⟶ B'} {b : A ⟶ B} {m : B ⟶ B'}
    {x : B ⟶ E} {x' : B' ⟶ E'} {m' : E ⟶ E'} {y : E ⟶ Z} {y' : E' ⟶ Z'} {n : Z ⟶ Z'}
    (h : a = b ≫ m) (h1 : m ≫ x' = x ≫ m') (h2 : m' ≫ y' = y ≫ n) :
    a ≫ x' ≫ y' = (b ≫ x ≫ y) ≫ n := by
  rw [h, Category.assoc, Category.assoc, Category.assoc, ← h2, ← Category.assoc m, h1,
    Category.assoc]

end HodgeAtoms.Stack
