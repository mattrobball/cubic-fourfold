module

public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite

namespace HodgeAtoms

universe u

/-- Currying through a lax and oplax monoidal functor: the image of the transpose of
`ρ ≫ b`, read through the internal-Hom comparison and the unit comparisons, is the transpose
of the image of `b`. -/
theorem curry_rightUnitor_map_ihomComparison
    {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    {D : Type*} [Category D] [MonoidalCategory D] [MonoidalClosed D]
    (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal] {A : C} (b : A ⟶ 𝟙_ C) :
    Functor.LaxMonoidal.ε F ≫ F.map (curry ((ρ_ A).hom ≫ b)) ≫
        (F.ihomComparison A).app (𝟙_ C) ≫ (ihom (F.obj A)).map (Functor.OplaxMonoidal.η F) =
      curry ((ρ_ (F.obj A)).hom ≫ F.map b ≫ Functor.OplaxMonoidal.η F) := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_eq, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [F.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev A,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc, ← uncurry_eq,
    uncurry_curry, Functor.LaxMonoidal.right_unitality, F.map_comp]
  simp only [Category.assoc]

/-- Precomposing the transpose of `ρ ≫ c` with the transpose of `f`. -/
theorem curry_rightUnitor_comp_pre_app
    {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    {A A' : C} (f : A' ⟶ A) (c : A ⟶ 𝟙_ C) :
    curry ((ρ_ A).hom ≫ c) ≫ (pre f).app (𝟙_ C) = curry ((ρ_ A').hom ≫ f ≫ c) := by
  rw [MonoidalClosed.curry_pre_app]
  congr 1
  rw [← Category.assoc, MonoidalCategory.rightUnitor_naturality, Category.assoc]

end HodgeAtoms
