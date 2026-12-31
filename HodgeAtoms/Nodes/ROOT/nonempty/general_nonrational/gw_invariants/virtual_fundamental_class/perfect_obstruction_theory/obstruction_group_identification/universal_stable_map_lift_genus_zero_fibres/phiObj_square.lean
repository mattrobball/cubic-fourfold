module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory

/-- In any category, a pasting square of five commuting conditions. -/
theorem phiObj_square {E : Type*} [Category E] {a b c y1 a1 z z2 y2 y3 t t' : E}
    (w1 : a ⟶ b) (w2 : b ⟶ c) (al : b ⟶ y1) (A1 : c ⟶ z) (nu : y1 ⟶ z)
    (A' : a ⟶ a1) (de : a1 ⟶ y1) (d1 : z ⟶ z2) (dd : y1 ⟶ y2)
    (nu2 : y2 ⟶ z2) (d2 : a1 ⟶ y3) (C : y3 ⟶ y2) (I1 : z2 ⟶ t)
    (v : t ⟶ t') (I' : y3 ⟶ t')
    (h1 : w1 ≫ al = A' ≫ de) (h2 : al ≫ nu = w2 ≫ A1)
    (h3 : nu ≫ d1 = dd ≫ nu2) (h4 : de ≫ dd = d2 ≫ C)
    (h5 : C ≫ nu2 ≫ I1 ≫ v = I') :
    (w1 ≫ w2) ≫ (A1 ≫ d1 ≫ I1) ≫ v = A' ≫ d2 ≫ I' := by
  calc
    (w1 ≫ w2) ≫ (A1 ≫ d1 ≫ I1) ≫ v
        = w1 ≫ w2 ≫ A1 ≫ d1 ≫ I1 ≫ v := by simp only [Category.assoc]
    _ = w1 ≫ (w2 ≫ A1) ≫ d1 ≫ I1 ≫ v := by simp only [Category.assoc]
    _ = w1 ≫ (al ≫ nu) ≫ d1 ≫ I1 ≫ v := by rw [h2]
    _ = (w1 ≫ al) ≫ nu ≫ d1 ≫ I1 ≫ v := by simp only [Category.assoc]
    _ = (A' ≫ de) ≫ nu ≫ d1 ≫ I1 ≫ v := by rw [h1]
    _ = A' ≫ de ≫ (nu ≫ d1) ≫ I1 ≫ v := by simp only [Category.assoc]
    _ = A' ≫ de ≫ (dd ≫ nu2) ≫ I1 ≫ v := by rw [h3]
    _ = A' ≫ (de ≫ dd) ≫ nu2 ≫ I1 ≫ v := by simp only [Category.assoc]
    _ = A' ≫ (d2 ≫ C) ≫ nu2 ≫ I1 ≫ v := by rw [h4]
    _ = A' ≫ d2 ≫ (C ≫ nu2 ≫ I1 ≫ v) := by simp only [Category.assoc]
    _ = A' ≫ d2 ≫ I' := by rw [h5]

end HodgeAtoms.Stack
