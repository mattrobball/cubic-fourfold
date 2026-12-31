module
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Category

public section
open CategoryTheory
namespace HodgeAtoms.Stack
/-- The comparison on the common curve restricts to the original marked
comparison through the two refinements of the section. -/
theorem bigJFixed_marked_restriction {Y C D₁ D₂ : Type*}
    [Category Y] [Category C] [Category D₁] [Category D₂]
    (v : Y ⥤ C) (d₁ : D₁ ⥤ Y) (d₂ : D₂ ⥤ Y)
    {x₁ y₁ : Y} {x₂ y₂ : Y} {a b c : D₁} {a' b' c' : D₂}
    (i : x₁ ⟶ d₁.obj a) (j : x₂ ⟶ d₂.obj a')
    (m : a ⟶ b) (m' : a' ⟶ b') (n : b ⟶ c) (n' : b' ⟶ c')
    (l : d₁.obj c ⟶ y₁) (l' : d₂.obj c' ⟶ y₂)
    (γ : v.obj x₁ ⟶ v.obj x₂) (η : v.obj y₁ ⟶ v.obj y₂)
    (r : v.obj (d₁.obj a) ⟶ v.obj (d₂.obj a'))
    (s : v.obj (d₁.obj b) ⟶ v.obj (d₂.obj b'))
    (t : v.obj (d₁.obj c) ⟶ v.obj (d₂.obj c'))
    (h : γ ≫ v.map j = v.map i ≫ r)
    (h₁ : r ≫ v.map (d₂.map m') = v.map (d₁.map m) ≫ s)
    (h₂ : s ≫ v.map (d₂.map n') = v.map (d₁.map n) ≫ t)
    (h₃ : t ≫ v.map l' = v.map l ≫ η) :
    γ ≫ v.map (j ≫ d₂.map m' ≫ d₂.map n' ≫ l') =
      v.map (i ≫ d₁.map m ≫ d₁.map n ≫ l) ≫ η := by
  simp only [Functor.map_comp,Category.assoc]
  rw [← Category.assoc γ,h,Category.assoc,← Category.assoc r,h₁,Category.assoc,
    ← Category.assoc s,h₂,Category.assoc,h₃]
end HodgeAtoms.Stack
