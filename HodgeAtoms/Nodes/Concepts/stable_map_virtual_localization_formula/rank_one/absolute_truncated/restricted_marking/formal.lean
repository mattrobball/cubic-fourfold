module

public import Mathlib.CategoryTheory.Iso

/-!
# The formal step for the restriction of a marking
-/

public section

open CategoryTheory

namespace HodgeAtoms

/-- Two squares which become equal to a commuting square after the same isomorphisms. -/
theorem restrictedMarking_formal {C : Type*} [Category C]
    {A₀ B₀ M₁ M₂ N₁ N₂ V₁ V₂ U₁ U₂ : C}
    {top : A₀ ⟶ M₁} {bot : B₀ ⟶ M₂} {θ' : A₀ ⟶ B₀} {e₁ : M₁ ⟶ N₁} {e₂ : M₂ ≅ N₂} {α' : N₁ ⟶ N₂}
    {τ₁ : N₁ ⟶ V₁} {τ₂ : N₂ ≅ V₂} {α : V₁ ⟶ V₂}
    {x : A₀ ⟶ U₁} {y : B₀ ⟶ U₂} {topX : U₁ ⟶ V₁} {botX : U₂ ⟶ V₂} {θ : U₁ ⟶ U₂}
    (face₁ : top ≫ e₁ ≫ τ₁ = x ≫ topX) (face₂ : bot ≫ e₂.hom ≫ τ₂.hom = y ≫ botX)
    (nat : α' ≫ τ₂.hom = τ₁ ≫ α) (over : θ' ≫ y = x ≫ θ) (mark : topX ≫ α = θ ≫ botX) :
    top ≫ e₁ ≫ α' ≫ e₂.inv = θ' ≫ bot := by
  rw [← cancel_mono e₂.hom, ← cancel_mono τ₂.hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [nat, face₂, reassoc_of% over, ← mark, ← reassoc_of% face₁]

/-- The square of an overlap, after the same map on both sides. -/
theorem restrictedOverlap_formal {C : Type*} [Category C] {A₀ A₁ B₀ B₁ B₂ A₂ V₁ V₂ : C}
    {εa : A₀ ⟶ A₁} {εb : B₀ ⟶ B₁} {θ₀ : A₀ ⟶ B₀} {θ₁ : A₁ ⟶ B₁} {sb : B₁ ⟶ B₂} {db : B₂ ⟶ V₂}
    {sa : A₁ ⟶ A₂} {da : A₂ ⟶ V₁} {θ : V₁ ⟶ V₂}
    (nat : εa ≫ θ₁ = θ₀ ≫ εb) (over : θ₁ ≫ sb ≫ db = sa ≫ da ≫ θ) :
    θ₀ ≫ εb ≫ sb ≫ db = εa ≫ sa ≫ da ≫ θ := by
  rw [← over, reassoc_of% nat]

end HodgeAtoms
