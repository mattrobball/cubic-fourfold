module
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- A map into a biproduct whose second component is zero sees only the first summand of a
map out of the biproduct. -/
theorem comp_biprod_desc_of_comp_snd_eq_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    {V W X A B Y : C} [HasBinaryBiproduct A B] (c : V ⟶ W) (a : W ⟶ X) (b : X ⟶ A ⊞ B)
    (hs : a ≫ b ≫ biprod.snd = 0) (f : A ⟶ Y) (w : B ⟶ Y) :
    c ≫ (a ≫ b) ≫ biprod.desc f w = c ≫ (a ≫ b) ≫ biprod.fst ≫ f := by
  have h : a ≫ b = ((a ≫ b) ≫ biprod.fst) ≫ biprod.inl := by
    apply biprod.hom_ext
    · simp
    · simp [hs]
  conv_lhs => rw [h]
  simp

end HodgeAtoms.Stack
