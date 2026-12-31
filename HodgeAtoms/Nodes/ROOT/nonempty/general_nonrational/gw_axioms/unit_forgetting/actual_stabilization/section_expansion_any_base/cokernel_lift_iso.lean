module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

public section

open CategoryTheory

namespace HodgeAtoms.Stack

open Limits Preadditive

/-- Eliminate the first summand when the first component is an isomorphism. -/
theorem cokernel_biprodLift_iso_snd {C : Type*} [Category C] [Preadditive C]
    {A B D : C} [HasBinaryBiproduct B D] (f : A ⟶ B) [IsIso f] (g : A ⟶ D)
    [HasCokernel (biprod.lift f g)] : Nonempty (cokernel (biprod.lift f g) ≅ D) := by
  let l := biprod.lift f g
  let r : B ⊞ D ⟶ A := biprod.fst ≫ inv f
  let p : B ⊞ D ⟶ D := biprod.snd - r ≫ g
  have hl : l ≫ r = 𝟙 A := by
    dsimp only [l, r]
    rw [← Category.assoc, biprod.lift_fst, IsIso.hom_inv_id]
  have hp : l ≫ p = 0 := by
    dsimp only [p]
    rw [comp_sub, ← Category.assoc, hl, Category.id_comp, biprod.lift_snd, sub_self]
  have hsplit : p ≫ biprod.inr = 𝟙 (B ⊞ D) - r ≫ l := by
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.inr_fst, comp_zero, sub_comp, Category.id_comp,
        Category.assoc, biprod.lift_fst]
      dsimp only [r]
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, sub_self]
    · rw [Category.assoc, biprod.inr_snd, Category.comp_id, sub_comp,
        Category.id_comp, Category.assoc, biprod.lift_snd]
  refine ⟨⟨cokernel.desc l p hp, biprod.inr ≫ cokernel.π l, ?_, ?_⟩⟩
  · apply (cancel_epi (cokernel.π l)).mp
    rw [← Category.assoc, cokernel.π_desc, ← Category.assoc, hsplit, sub_comp,
      Category.assoc, cokernel.condition, comp_zero, sub_zero, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, cokernel.π_desc]
    dsimp only [p, r]
    rw [comp_sub, biprod.inr_snd, ← Category.assoc, ← Category.assoc, biprod.inr_fst,
      zero_comp, zero_comp, sub_zero]

end HodgeAtoms.Stack
