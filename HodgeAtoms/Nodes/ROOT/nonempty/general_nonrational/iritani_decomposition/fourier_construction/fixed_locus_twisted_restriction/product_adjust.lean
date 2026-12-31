module
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.CategoryTheory.Triangulated.TriangleShift
public section
open CategoryTheory Limits Pretriangulated
namespace HodgeAtoms.Stack

/-- Invertibility of the identity plus a composite passes to the other order. -/
theorem bigJFixed_product_unit {C : Type*} [Category* C] [Preadditive C] {P B : C}
    (a : B ⟶ P) (h : P ⟶ B) (n : ℤ) (u : IsIso (𝟙 P + n • (h ≫ a))) :
    IsIso (𝟙 B + n • (a ≫ h)) := by
  let f := 𝟙 P + n • (h ≫ a)
  let g := 𝟙 B + n • (a ≫ h)
  have ha : g ≫ a = a ≫ f := by
    simp [f,g,Preadditive.add_comp,Preadditive.comp_add]
  have hh : h ≫ g = f ≫ h := by
    simp [f,g,Preadditive.add_comp,Preadditive.comp_add]
  change IsIso g
  refine ⟨𝟙 B - n • (a ≫ inv f ≫ h), ?_, ?_⟩
  · rw [Preadditive.comp_sub, Category.comp_id, Preadditive.comp_zsmul,
      reassoc_of% ha, IsIso.hom_inv_id_assoc]
    exact add_sub_cancel_right _ _
  · rw [Preadditive.sub_comp, Category.id_comp, Preadditive.zsmul_comp, Category.assoc,
      Category.assoc, hh, IsIso.inv_hom_id_assoc]
    exact add_sub_cancel_right _ _

/-- A quadratic correction sends a chosen lift to the prescribed one
whenever both linear factors are invertible on the first summand. -/
theorem bigJFixed_product_adjust {C : Type*} [Category* C] [Preadditive C] {P A B : C}
    (a : B ⟶ P) (h : P ⟶ B) (i j : A ⟶ B)
    (hi : i ≫ a ≫ h = j - i) (hj : (j - i) ≫ a = 0)
    (n : ℤ) (hn : IsIso (𝟙 P + n • (h ≫ a))) (hm : IsIso (𝟙 P + (1-n) • (h ≫ a))) :
    ∃ e : B ≅ B, i ≫ e.hom = j := by
  have := bigJFixed_product_unit a h n hn
  have := bigJFixed_product_unit a h (1-n) hm
  refine ⟨asIso (𝟙 B + n • (a ≫ h)) ≪≫ asIso (𝟙 B + (1-n) • (a ≫ h)), ?_⟩
  rw [Iso.trans_hom, asIso_hom, asIso_hom, ← Category.assoc i]
  simp only [Preadditive.comp_add,
    Category.comp_id, Preadditive.comp_zsmul, hi]
  rw [Preadditive.add_comp, hi, Preadditive.zsmul_comp, ← Category.assoc (j-i), hj,
    zero_comp, smul_zero, add_zero, add_assoc, ← add_smul, show n + (1 - n) = 1 by omega, one_smul, add_comm, sub_add_cancel]

end HodgeAtoms.Stack
