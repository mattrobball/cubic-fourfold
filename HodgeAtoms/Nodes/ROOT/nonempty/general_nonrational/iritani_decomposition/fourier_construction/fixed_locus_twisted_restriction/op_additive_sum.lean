module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

/-- An additive contravariant functor turns a finite direct sum into the direct sum of the
values: the inclusions go to the images of the projections and the images of the inclusions
are the projections. -/
theorem bigJFixed_op_additive_sum {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : Cᵒᵖ ⥤ D) [F.Additive] {n : ℕ} (Z : Fin n → C) [HasBiproduct Z]
    [HasBiproduct fun j => F.obj (op (Z j))] :
    ∃ e : (⨁ fun j => F.obj (op (Z j))) ≅ F.obj (op (⨁ Z)),
      (∀ j, biproduct.ι (fun j => F.obj (op (Z j))) j ≫ e.hom = F.map (biproduct.π Z j).op) ∧
      ∀ j, e.hom ≫ F.map (biproduct.ι Z j).op = biproduct.π (fun j => F.obj (op (Z j))) j := by
  have key : ∀ i j, F.map (biproduct.π Z i).op ≫ F.map (biproduct.ι Z j).op =
      biproduct.ι (fun j => F.obj (op (Z j))) i ≫ biproduct.π (fun j => F.obj (op (Z j))) j := by
    intro i j
    rw [← F.map_comp, ← op_comp]
    by_cases h : j = i
    · subst h
      rw [biproduct.ι_π_self, biproduct.ι_π_self, op_id, F.map_id]
    · rw [biproduct.ι_π_ne Z h, biproduct.ι_π_ne _ (Ne.symm h), op_zero, F.map_zero]
  have tot : ∀ j, F.map (biproduct.ι Z j).op ≫ F.map (biproduct.π Z j).op =
      F.map (biproduct.π Z j ≫ biproduct.ι Z j).op := fun j => by
    rw [← F.map_comp, ← op_comp]
  refine ⟨⟨biproduct.desc fun j => F.map (biproduct.π Z j).op,
    biproduct.lift fun j => F.map (biproduct.ι Z j).op, ?_, ?_⟩,
    fun j => biproduct.ι_desc _ j, fun j => ?_⟩
  · apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id, key]
  · rw [biproduct.lift_desc]
    simp only [tot]
    rw [← F.map_sum, ← op_sum, biproduct.total, op_id, F.map_id]
  · apply biproduct.hom_ext'
    intro i
    rw [biproduct.ι_desc_assoc, key]

end HodgeAtoms.Stack
