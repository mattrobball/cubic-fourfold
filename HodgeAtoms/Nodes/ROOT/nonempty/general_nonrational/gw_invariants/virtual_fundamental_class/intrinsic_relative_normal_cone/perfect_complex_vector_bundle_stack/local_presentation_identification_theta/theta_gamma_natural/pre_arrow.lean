module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- The morphism of arrows induced by precomposition in a closed monoidal category:
an arrow morphism `s : a ⟶ a'` gives a morphism from the transpose arrow at `a'`
to the transpose arrow at `a`. -/
def preArrow {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    {a a' : Arrow C} (s : a ⟶ a') :
    Arrow.mk ((MonoidalClosed.pre a'.hom).app (𝟙_ C)) ⟶
      Arrow.mk ((MonoidalClosed.pre a.hom).app (𝟙_ C)) :=
  Arrow.homMk ((MonoidalClosed.pre s.right).app (𝟙_ C))
    ((MonoidalClosed.pre s.left).app (𝟙_ C)) (by
      have h := congrArg (fun t => MonoidalClosed.pre t)
        (Arrow.w s : s.left ≫ a'.hom = a.hom ≫ s.right)
      simp only [MonoidalClosed.pre_map] at h
      exact (congrArg (fun τ => τ.app (𝟙_ C)) h).symm)

/-- The left component of `preArrow s` is precomposition by the right component of `s`. -/
theorem preArrow_left {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    {a a' : Arrow C} (s : a ⟶ a') :
    (preArrow s).left = (MonoidalClosed.pre s.right).app (𝟙_ C) := by
  rfl

/-- The right component of `preArrow s` is precomposition by the left component of `s`. -/
theorem preArrow_right {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    {a a' : Arrow C} (s : a ⟶ a') :
    (preArrow s).right = (MonoidalClosed.pre s.left).app (𝟙_ C) := by
  rfl

end HodgeAtoms
