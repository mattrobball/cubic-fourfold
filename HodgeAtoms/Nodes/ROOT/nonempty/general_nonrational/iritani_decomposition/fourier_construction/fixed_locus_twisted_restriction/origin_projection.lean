module
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Category

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- The base comparison on the common origin, with both transition maps
oriented from the second frame towards the first. -/
theorem bigJFixed_origin_projection {Y B C M : Type*}
    [Category Y] [Category B] [Quiver.IsThin B] [Category C] [Category M]
    (v : Y ⥤ C) (p : C ⥤ M) (f : Y ⥤ B) (l : B ⥤ M) (χ : v ⋙ p ⟶ f ⋙ l)
    {x₁ x₂ y₁ y₂ : Y} {r₁ r₂ b₁ b₂ d₁ d₂ : B} {z₁ z₂ : C}
    (i : x₁ ⟶ y₁) (j : x₂ ⟶ y₂) (a : f.obj y₁ ⟶ r₁) (b : f.obj y₂ ⟶ r₂)
    (γ : v.obj y₁ ⟶ v.obj y₂) (β : l.obj r₁ ⟶ l.obj r₂)
    (h : χ.app y₁ ≫ l.map a ≫ β = p.map γ ≫ χ.app y₂ ≫ l.map b)
    (e₁ : z₁ ⟶ v.obj x₁) (e₂ : z₂ ⟶ v.obj x₂)
    (α : z₁ ⟶ z₂) (α' : z₂ ⟶ z₁) (ha : α' ≫ α = 𝟙 _)
    (e : α ≫ e₂ ≫ v.map j = (e₁ ≫ v.map i) ≫ γ)
    (q₁ : f.obj x₁ ⟶ b₁) (q₂ : f.obj x₂ ⟶ b₂)
    (s₁ : b₁ ⟶ d₁) (s₂ : b₂ ⟶ d₂)
    (w₁ : d₁ ⟶ r₁) (w₂ : d₂ ⟶ r₂)
    (δ : l.obj d₂ ⟶ l.obj d₁) [Mono (l.map w₁ ≫ β)]
    (hd : δ ≫ l.map w₁ ≫ β = l.map w₂) :
    p.map α' ≫ (p.map e₁ ≫ χ.app x₁ ≫ l.map q₁) ≫ l.map s₁ =
      (p.map e₂ ≫ χ.app x₂ ≫ l.map q₂) ≫ l.map s₂ ≫ δ := by
  have hi : p.map (v.map i) ≫ χ.app y₁ = χ.app x₁ ≫ l.map (f.map i) := χ.naturality i
  have hj : p.map (v.map j) ≫ χ.app y₂ = χ.app x₂ ≫ l.map (f.map j) := χ.naturality j
  have he : α' ≫ e₁ ≫ v.map i ≫ γ = e₂ ≫ v.map j := by
    rw [← Category.assoc e₁,← e,← Category.assoc,ha,Category.id_comp]
  apply (cancel_mono (l.map w₁ ≫ β)).mp
  have h₁ : q₁ ≫ s₁ ≫ w₁ = f.map i ≫ a := Subsingleton.elim _ _
  have h₂ : q₂ ≫ s₂ ≫ w₂ = f.map j ≫ b := Subsingleton.elim _ _
  simp only [Category.assoc,hd]
  rw [← Category.assoc (l.map s₁),← l.map_comp,← Category.assoc (l.map q₁),← l.map_comp,
    h₁,← l.map_comp s₂,← l.map_comp q₂,h₂,l.map_comp,l.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (χ.app x₁),← hi,← Category.assoc (χ.app x₂),← hj,
    Category.assoc,Category.assoc,h]
  simp only [← Category.assoc,← p.map_comp]
  simp only [Category.assoc] at he ⊢
  rw [he]
end HodgeAtoms.Stack
