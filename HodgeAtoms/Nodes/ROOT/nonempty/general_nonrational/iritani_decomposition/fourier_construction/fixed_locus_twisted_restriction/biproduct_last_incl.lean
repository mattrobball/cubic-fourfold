module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasFiniteBiproducts C]
  [HasBinaryBiproducts C]

/-- A finite sum over a nonempty range of indices is the sum over the earlier
indices plus the last summand. The earlier range may be empty. -/
theorem bigJFixed_biproduct_last_incl {n : ℕ} (P : Fin (n + 1) → C) :
    ∃ Ξ : (⨁ fun i : Fin n => P i.castSucc) ⊞ P (Fin.last n) ≅ ⨁ P,
      (∀ i : Fin n, biproduct.ι (fun i : Fin n => P i.castSucc) i ≫
        biprod.inl ≫ Ξ.hom = biproduct.ι P i.castSucc) ∧
      biprod.inr ≫ Ξ.hom = biproduct.ι P (Fin.last n) ∧
      (∀ i : Fin n, biproduct.ι P i.castSucc ≫ Ξ.inv =
        biproduct.ι (fun i : Fin n => P i.castSucc) i ≫ biprod.inl) ∧
      biproduct.ι P (Fin.last n) ≫ Ξ.inv = biprod.inr := by
  obtain ⟨hom, hhom⟩ : ∃ hom : (⨁ fun i : Fin n => P i.castSucc) ⊞ P (Fin.last n) ⟶
      ⨁ P, hom = biprod.desc (biproduct.desc fun i : Fin n => biproduct.ι P i.castSucc)
        (biproduct.ι P (Fin.last n)) := ⟨_, rfl⟩
  obtain ⟨inv, hinv⟩ : ∃ inv : ⨁ P ⟶
      (⨁ fun i : Fin n => P i.castSucc) ⊞ P (Fin.last n),
      inv = biproduct.desc (fun j => Fin.lastCases
        (motive := fun j => P j ⟶ (⨁ fun i : Fin n => P i.castSucc) ⊞ P (Fin.last n))
        biprod.inr (fun i => biproduct.ι (fun i : Fin n => P i.castSucc) i ≫ biprod.inl)
        j) := ⟨_, rfl⟩
  have i₁ : ∀ i : Fin n, biproduct.ι P i.castSucc ≫ inv =
      biproduct.ι (fun i : Fin n => P i.castSucc) i ≫ biprod.inl := fun i => by
    rw [hinv, biproduct.ι_desc, Fin.lastCases_castSucc]
  have i₂ : biproduct.ι P (Fin.last n) ≫ inv = biprod.inr := by
    rw [hinv, biproduct.ι_desc, Fin.lastCases_last]
  have h₁ : ∀ i : Fin n, biproduct.ι (fun i : Fin n => P i.castSucc) i ≫
      biprod.inl ≫ hom = biproduct.ι P i.castSucc := fun i => by
    rw [hhom, biprod.inl_desc, biproduct.ι_desc]
  have h₂ : biprod.inr ≫ hom = biproduct.ι P (Fin.last n) := by
    rw [hhom, biprod.inr_desc]
  refine ⟨⟨hom, inv, ?_, ?_⟩, h₁, h₂, i₁, i₂⟩
  · apply biprod.hom_ext'
    · apply biproduct.hom_ext'
      intro i
      rw [Category.comp_id, reassoc_of% (h₁ i), i₁]
    · rw [Category.comp_id, reassoc_of% h₂, i₂]
  · apply biproduct.hom_ext'
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Category.comp_id, reassoc_of% i₂, h₂]
    · rw [Category.comp_id, reassoc_of% (i₁ i), h₁]

end HodgeAtoms.Stack
