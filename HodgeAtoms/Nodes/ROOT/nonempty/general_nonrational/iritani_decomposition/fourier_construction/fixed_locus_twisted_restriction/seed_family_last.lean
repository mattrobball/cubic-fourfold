module

public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- A seed plus a sum of `n` objects is one sum of `n + 1` objects, the seed last: the
inclusion at the last index is the inclusion of the seed and the inclusion at the index of
`j` is the inclusion of the `j`-th object. -/
theorem bigJFixed_seed_family_last {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {n : ℕ} {X₀ : C} {X : Fin n → C} [HasBiproduct X]
    {P : Fin (n + 1) → C} [HasBiproduct P] (c₀ : P (Fin.last n) ≅ X₀)
    (c : ∀ j : Fin n, P j.castSucc ≅ X j) :
    ∃ e : (⨁ P) ≅ X₀ ⊞ ⨁ X,
      biproduct.ι P (Fin.last n) ≫ e.hom = c₀.hom ≫ biprod.inl ∧
      ∀ j : Fin n,
        biproduct.ι P j.castSucc ≫ e.hom = (c j).hom ≫ biproduct.ι X j ≫ biprod.inr := by
  let f : ∀ j : Fin (n + 1), P j ⟶ X₀ ⊞ ⨁ X :=
    Fin.lastCases (motive := fun j => P j ⟶ X₀ ⊞ ⨁ X) (c₀.hom ≫ biprod.inl)
      (fun j => (c j).hom ≫ biproduct.ι X j ≫ biprod.inr)
  have f0 : f (Fin.last n) = c₀.hom ≫ biprod.inl := Fin.lastCases_last
  have fs : ∀ j : Fin n, f j.castSucc = (c j).hom ≫ biproduct.ι X j ≫ biprod.inr :=
    fun j => Fin.lastCases_castSucc j
  refine ⟨⟨biproduct.desc f, biprod.desc (c₀.inv ≫ biproduct.ι P (Fin.last n))
    (biproduct.desc fun j => (c j).inv ≫ biproduct.ι P j.castSucc), ?_, ?_⟩, ?_, fun j => ?_⟩
  · apply biproduct.hom_ext'
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [biproduct.ι_desc_assoc, f0, Category.assoc, biprod.inl_desc, Iso.hom_inv_id_assoc,
        Category.comp_id]
    · rw [biproduct.ι_desc_assoc, fs, Category.assoc, Category.assoc, biprod.inr_desc,
        biproduct.ι_desc, Iso.hom_inv_id_assoc, Category.comp_id]
  · apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Category.assoc, biproduct.ι_desc, f0, Iso.inv_hom_id_assoc,
        Category.comp_id]
    · apply biproduct.hom_ext'
      intro j
      rw [biprod.inr_desc_assoc, biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_desc, fs,
        Iso.inv_hom_id_assoc, Category.comp_id]
  · exact (biproduct.ι_desc f (Fin.last n)).trans f0
  · exact (biproduct.ι_desc f j.castSucc).trans (fs j)

end HodgeAtoms.Stack
