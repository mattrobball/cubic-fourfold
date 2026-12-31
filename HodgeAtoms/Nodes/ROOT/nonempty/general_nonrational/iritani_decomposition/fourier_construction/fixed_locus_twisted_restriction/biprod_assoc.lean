module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasBinaryBiproducts C] (P Q R : C)

/-- Regrouping a sum of three objects sends the first summand to the first summand. -/
theorem bigJFixed_biprod_assoc_hom_inl :
    (biprod.inl : P ⟶ P ⊞ Q) ≫ (biprod.inl : P ⊞ Q ⟶ (P ⊞ Q) ⊞ R) ≫
      (biprod.associator P Q R).hom = biprod.inl := by
  ext <;> simp

/-- Regrouping a sum of three objects sends the middle summand to the middle summand. -/
theorem bigJFixed_biprod_assoc_hom_mid :
    (biprod.inr : Q ⟶ P ⊞ Q) ≫ (biprod.inl : P ⊞ Q ⟶ (P ⊞ Q) ⊞ R) ≫
      (biprod.associator P Q R).hom = (biprod.inl : Q ⟶ Q ⊞ R) ≫ biprod.inr := by
  ext <;> simp

/-- The inverse regrouping of a sum of three objects on the first summand. -/
theorem bigJFixed_biprod_assoc_inv_inl :
    (biprod.inl : P ⟶ P ⊞ (Q ⊞ R)) ≫ (biprod.associator P Q R).inv =
      (biprod.inl : P ⟶ P ⊞ Q) ≫ biprod.inl := by
  ext <;> simp

/-- The inverse regrouping of a sum of three objects on the middle summand. -/
theorem bigJFixed_biprod_assoc_inv_mid :
    (biprod.inl : Q ⟶ Q ⊞ R) ≫ (biprod.inr : Q ⊞ R ⟶ P ⊞ (Q ⊞ R)) ≫
      (biprod.associator P Q R).inv = (biprod.inr : Q ⟶ P ⊞ Q) ≫ biprod.inl := by
  ext <;> simp

/-- The inverse regrouping of a sum of three objects on the last summand. -/
theorem bigJFixed_biprod_assoc_inv_inr :
    (biprod.inr : R ⟶ Q ⊞ R) ≫ (biprod.inr : Q ⊞ R ⟶ P ⊞ (Q ⊞ R)) ≫
      (biprod.associator P Q R).inv = biprod.inr := by
  ext <;> simp

end HodgeAtoms.Stack
