module
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Two compatible maps into étale charts factor locally through a common
affine étale chart, on an affine open neighbourhood of the given point. -/
theorem bigJFixed_common_etale {C T₁ T₂ S : Scheme.{0}}
    (g₁ : T₁ ⟶ C) (g₂ : T₂ ⟶ C) [Etale g₁] [Etale g₂]
    (a₁ : S ⟶ T₁) (a₂ : S ⟶ T₂) (h : a₁ ≫ g₁ = a₂ ≫ g₂) (x : S) :
    ∃ (B R : CommRingCat.{0}) (e : Spec R ⟶ S), IsOpenImmersion e ∧ x ∈ Set.range e ∧
      ∃ (k₁ : Spec B ⟶ T₁) (k₂ : Spec B ⟶ T₂), Etale k₁ ∧ Etale k₂ ∧ k₁ ≫ g₁ = k₂ ≫ g₂ ∧
        ∃ w : Spec R ⟶ Spec B, w ≫ k₁ = e ≫ a₁ ∧ w ≫ k₂ = e ≫ a₂ := by
  let f := pullback.lift a₁ a₂ h
  obtain ⟨B, b, hb, hx, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show f x ∈ (⊤ : (pullback g₁ g₂).Opens) from trivial)
  obtain ⟨R, e, he, hxe, sub⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x ∈ f ⁻¹ᵁ b.opensRange from hx)
  have hs : Set.range (e ≫ f) ⊆ Set.range b := by
    rintro _ ⟨y,rfl⟩
    exact sub ⟨y,rfl⟩
  refine ⟨B, R, e, he, hxe, b ≫ pullback.fst _ _, b ≫ pullback.snd _ _,
    inferInstance, inferInstance, ?_, IsOpenImmersion.lift b (e ≫ f) hs, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition]
  · rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc]
    exact congrArg (e ≫ ·) (pullback.lift_fst a₁ a₂ h)
  · rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc]
    exact congrArg (e ≫ ·) (pullback.lift_snd a₁ a₂ h)

end HodgeAtoms.Stack
