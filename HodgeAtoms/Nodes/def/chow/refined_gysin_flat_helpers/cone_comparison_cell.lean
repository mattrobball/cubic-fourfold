module

public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Two chains of invertible cells

The map of deformation spaces and the maps to the deformation space of the base agree up to a cell,
and so do the two maps from the cone to the cone of the base.
-/

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

variable {B : Type*} [Bicategory B]

/-- The two maps to the ambient object agree. -/
theorem nonempty_iso_projection {D₁ D M M₁ Z Z₁ Y : B} {m : D₁ ⟶ D} {F : D ⟶ M} {F₁ : D₁ ⟶ M₁}
    {φ : M₁ ⟶ M} {P : D ⟶ Z} {P₁ : D₁ ⟶ Z₁} {R : M ⟶ Y} {R₁ : M₁ ⟶ Y} {g : Z ⟶ Y} {p : Z₁ ⟶ Z}
    {g₁ : Z₁ ⟶ Y} (h₁ : Nonempty (F ≫ R ≅ P ≫ g)) (h₂ : Nonempty (m ≫ P ≅ P₁ ≫ p))
    (h₃ : Nonempty (F₁ ≫ R₁ ≅ P₁ ≫ g₁)) (h₄ : Nonempty (φ ≫ R ≅ R₁))
    (h₅ : Nonempty (g₁ ≅ p ≫ g)) : Nonempty ((m ≫ F) ≫ R ≅ (F₁ ≫ φ) ≫ R) := by
  obtain ⟨a₁⟩ := h₁
  obtain ⟨a₂⟩ := h₂
  obtain ⟨a₃⟩ := h₃
  obtain ⟨a₄⟩ := h₄
  obtain ⟨a₅⟩ := h₅
  exact ⟨α_ m F R ≪≫ Bicategory.whiskerLeftIso m a₁ ≪≫ (α_ m P g).symm ≪≫
    Bicategory.whiskerRightIso a₂ g ≪≫ α_ P₁ p g ≪≫ Bicategory.whiskerLeftIso P₁ a₅.symm ≪≫
    a₃.symm ≪≫ Bicategory.whiskerLeftIso F₁ a₄.symm ≪≫ (α_ F₁ φ R).symm⟩

/-- The two maps from the cone agree after the inclusion of the zero fibre of the base. -/
theorem nonempty_iso_cone {C C₁ N N₁ M₀ M₀₁ D D₁ M M₁ : B} {c : C₁ ⟶ C} {e : C ⟶ N} {e₁ : C₁ ⟶ N₁}
    {t : N ⟶ M₀} {t₁ : N₁ ⟶ M₀₁} {φ₀ : M₀₁ ⟶ M₀} {i : M₀ ⟶ M} {i₁ : M₀₁ ⟶ M₁} {φ : M₁ ⟶ M}
    {j : C ⟶ D} {j₁ : C₁ ⟶ D₁} {m : D₁ ⟶ D} {F : D ⟶ M} {F₁ : D₁ ⟶ M₁}
    (h₁ : Nonempty (c ≫ j ≅ j₁ ≫ m)) (h₂ : Nonempty ((e ≫ t) ≫ i ≅ j ≫ F))
    (h₃ : Nonempty ((e₁ ≫ t₁) ≫ i₁ ≅ j₁ ≫ F₁)) (h₄ : Nonempty (φ₀ ≫ i ≅ i₁ ≫ φ))
    (h₅ : Nonempty (m ≫ F ≅ F₁ ≫ φ)) :
    Nonempty ((e₁ ≫ t₁ ≫ φ₀) ≫ i ≅ ((c ≫ e) ≫ t) ≫ i) := by
  obtain ⟨a₁⟩ := h₁
  obtain ⟨a₂⟩ := h₂
  obtain ⟨a₃⟩ := h₃
  obtain ⟨a₄⟩ := h₄
  obtain ⟨a₅⟩ := h₅
  exact ⟨Bicategory.whiskerRightIso (α_ e₁ t₁ φ₀).symm i ≪≫ α_ (e₁ ≫ t₁) φ₀ i ≪≫
    Bicategory.whiskerLeftIso (e₁ ≫ t₁) a₄ ≪≫ (α_ (e₁ ≫ t₁) i₁ φ).symm ≪≫
    Bicategory.whiskerRightIso a₃ φ ≪≫ α_ j₁ F₁ φ ≪≫ Bicategory.whiskerLeftIso j₁ a₅.symm ≪≫
    (α_ j₁ m F).symm ≪≫ Bicategory.whiskerRightIso a₁.symm F ≪≫ α_ c j F ≪≫
    Bicategory.whiskerLeftIso c a₂.symm ≪≫ (α_ c (e ≫ t) i).symm ≪≫
    Bicategory.whiskerRightIso (α_ c e t).symm i⟩

end HodgeAtoms
