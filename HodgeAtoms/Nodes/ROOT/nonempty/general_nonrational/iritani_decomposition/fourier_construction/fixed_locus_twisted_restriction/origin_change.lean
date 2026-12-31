module
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Groupoid

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Replace the original overlap cell by the refined one after changing
the two lifts of the test point by the given arrows. -/
theorem bigJFixed_origin_change {R₁ R₂ C M : Type*} [Category R₁] [Category R₂]
    [Groupoid C] [Groupoid M] (p : C ⥤ M)
    (w₁ v₁ : R₁ ⥤ C) (w₂ v₂ : R₂ ⥤ C)
    {s₁ x₁ z₁ : R₁} {s₂ x₂ z₂ : R₂}
    (r₁ : s₁ ⟶ x₁) (r₂ : s₂ ⟶ x₂) (j₁ : x₁ ⟶ z₁) (j₂ : x₂ ⟶ z₂)
    (ζ₁ : w₁.obj x₁ ⟶ v₁.obj x₁) (ζ₂ : w₂.obj x₂ ⟶ v₂.obj x₂)
    (u₁ : w₁.obj z₁ ⟶ v₁.obj z₁) (u₂ : w₂.obj z₂ ⟶ v₂.obj z₂)
    (h₁ : w₁.map j₁ ≫ u₁ = ζ₁ ≫ v₁.map j₁)
    (h₂ : w₂.map j₂ ≫ u₂ = ζ₂ ≫ v₂.map j₂)
    (δ : v₁.obj x₁ ⟶ v₂.obj x₂) (α : v₁.obj z₁ ⟶ v₂.obj z₂)
    (hδ : δ ≫ v₂.map j₂ = v₁.map j₁ ≫ α)
    {l₁ l₂ : C} (e : l₁ ⟶ l₂) (χ₁ : p.obj l₁ ⟶ p.obj (w₁.obj s₁))
    (χ₂ : p.obj l₂ ⟶ p.obj (w₂.obj s₂))
    (he : (χ₁ ≫ p.map (w₁.map (r₁ ≫ j₁))) ≫ p.map (u₁ ≫ α) =
      p.map e ≫ (χ₂ ≫ p.map (w₂.map (r₂ ≫ j₂))) ≫ p.map u₂) :
    χ₁ ≫ p.map (w₁.map r₁) ≫ p.map (ζ₁ ≫ δ) =
      p.map e ≫ χ₂ ≫ p.map (w₂.map r₂) ≫ p.map ζ₂ := by
  apply (cancel_mono (p.map (v₂.map j₂))).mp
  simp only [w₁.map_comp,w₂.map_comp,p.map_comp,Category.assoc] at he ⊢
  rw [← Category.assoc (p.map (w₁.map j₁)),← p.map_comp,h₁,p.map_comp,Category.assoc (p.map ζ₁),
    ← p.map_comp (v₁.map j₁),← hδ,p.map_comp,
    ← p.map_comp (w₂.map j₂),h₂,p.map_comp] at he
  exact he
end HodgeAtoms.Stack
