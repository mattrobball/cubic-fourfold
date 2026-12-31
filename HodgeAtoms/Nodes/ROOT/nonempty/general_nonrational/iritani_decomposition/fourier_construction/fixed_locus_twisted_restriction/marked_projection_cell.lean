module
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Category

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- A base equation computed on lifts in the pulled curve descends to the
original chart by naturality of its Cartesian comparison. -/
theorem bigJFixed_marked_projection_cell {Y B C M : Type*}
    [Category Y] [Category B] [Category C] [Category M]
    (v : Y ⥤ C) (p : C ⥤ M) (f : Y ⥤ B) (l : B ⥤ M) (χ : v ⋙ p ⟶ f ⋙ l)
    {x₁ x₂ y₁ y₂ : Y} {r₁ r₂ : B}
    (i : x₁ ⟶ y₁) (j : x₂ ⟶ y₂) (a : f.obj y₁ ⟶ r₁) (b : f.obj y₂ ⟶ r₂)
    (γ : v.obj y₁ ⟶ v.obj y₂) (δ : v.obj x₁ ⟶ v.obj x₂) (β : l.obj r₁ ⟶ l.obj r₂)
    (h : χ.app y₁ ≫ l.map a ≫ β = p.map γ ≫ χ.app y₂ ≫ l.map b)
    (e : δ ≫ v.map j = v.map i ≫ γ) :
    χ.app x₁ ≫ l.map (f.map i ≫ a) ≫ β =
      p.map δ ≫ χ.app x₂ ≫ l.map (f.map j ≫ b) := by
  have hi : p.map (v.map i) ≫ χ.app y₁ = χ.app x₁ ≫ l.map (f.map i) := χ.naturality i
  have hj : p.map (v.map j) ≫ χ.app y₂ = χ.app x₂ ≫ l.map (f.map j) := χ.naturality j
  rw [l.map_comp,l.map_comp,Category.assoc,← Category.assoc (χ.app x₁),← hi,
    ← Category.assoc (χ.app x₂),← hj,Category.assoc, h,← Category.assoc,
    ← Functor.map_comp,← e,Functor.map_comp,Category.assoc,Category.assoc]
end HodgeAtoms.Stack
