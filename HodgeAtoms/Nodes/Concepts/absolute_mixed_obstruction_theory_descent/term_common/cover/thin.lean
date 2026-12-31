module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public section

open CategoryTheory

namespace HodgeAtoms

/-- Transport the agreement of two trivializations along arrows of the objects
they compare, when the parameter categories have at most one arrow between
two objects. -/
theorem trivialization_transport {A S K₁ K₂ : Type*} [Category* A] [Category* S] [Category* K₁]
    [Category* K₂] (n : S ⥤ A) (c₁ : K₁ ⥤ A) (c₂ : K₂ ⥤ A)
    (thinS : ∀ {x y : S} (f g : x ⟶ y), f = g) (thin₁ : ∀ {x y : K₁} (f g : x ⟶ y), f = g)
    (thin₂ : ∀ {x y : K₂} (f g : x ⟶ y), f = g)
    {a₁ a₁' a₂ a₂' : S} {k₁ k₁' m₁ m₁' : K₁} {k₂ k₂' m₂ m₂' : K₂}
    {t₁ : n.obj a₁ ⟶ c₁.obj k₁} {t₁' : n.obj a₁' ⟶ c₁.obj k₁'}
    {t₂ : n.obj a₂ ⟶ c₂.obj k₂} {t₂' : n.obj a₂' ⟶ c₂.obj k₂'}
    {γ : c₁.obj m₁ ⟶ c₂.obj m₂} {γ' : c₁.obj m₁' ⟶ c₂.obj m₂'}
    (f₁ : a₁ ⟶ a₁') (F₁ : k₁ ⟶ k₁') (h₁ : n.map f₁ ≫ t₁' = t₁ ≫ c₁.map F₁)
    (f₂ : a₂ ⟶ a₂') (F₂ : k₂ ⟶ k₂') (h₂ : n.map f₂ ≫ t₂' = t₂ ≫ c₂.map F₂)
    (E₁ : m₁ ⟶ m₁') (E₂ : m₂ ⟶ m₂') [IsIso E₂] (hγ : c₁.map E₁ ≫ γ' = γ ≫ c₂.map E₂)
    (ζ : a₂ ⟶ a₁) (ζ' : a₂' ⟶ a₁') (r₁ : k₁ ⟶ m₁) (r₁' : k₁' ⟶ m₁') (r₂ : k₂ ⟶ m₂)
    (r₂' : k₂' ⟶ m₂')
    (h : n.map ζ' ≫ t₁' ≫ c₁.map r₁' ≫ γ' = t₂' ≫ c₂.map r₂') :
    n.map ζ ≫ t₁ ≫ c₁.map r₁ ≫ γ = t₂ ≫ c₂.map r₂ := by
  apply (cancel_mono (c₂.map E₂)).mp
  simp only [Category.assoc]
  rw [← hγ, ← c₁.map_comp_assoc, thin₁ (r₁ ≫ E₁) (F₁ ≫ r₁'), c₁.map_comp_assoc, ← reassoc_of% h₁,
    ← n.map_comp_assoc, thinS (ζ ≫ f₁) (f₂ ≫ ζ'), n.map_comp_assoc, h, reassoc_of% h₂,
    ← c₂.map_comp, ← c₂.map_comp, thin₂ (F₂ ≫ r₂') (r₂ ≫ E₂)]

end HodgeAtoms
