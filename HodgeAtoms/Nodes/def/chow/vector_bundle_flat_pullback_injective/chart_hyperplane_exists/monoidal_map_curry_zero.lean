module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import StacksFrontier.CategoryTheory.Monoidal.InternalHomUnitQuotient

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

/-- A strong monoidal functor takes the transpose of a map to zero exactly when it takes
that map to zero, provided the source object has a left dual. -/
theorem monoidal_map_curry_zero_iff
    {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalClosed C] [MonoidalClosed D] [Preadditive D] [MonoidalPreadditive D]
    (F : C ⥤ D) [F.Monoidal] {A B : C} [HasLeftDual A] (f : A ⟶ B) :
    F.map (curry' f) = 0 ↔ F.map f = 0 := by
  haveI : IsIso (F.ihomComparison A) :=
    Functor.ihomComparison_isIso_of_exactPairing F (ᘁA) A
  have hnat : Functor.LaxMonoidal.ε F ≫ F.map (curry' f) ≫
      (F.ihomComparison A).app B = curry' (F.map f) := by
    dsimp only [curry']
    apply (uncurry_injective (A := F.obj A) (X := F.obj B) (Y := 𝟙_ D))
    rw [uncurry_curry, ← Category.assoc, uncurry_natural_left,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, F.uncurry_ihomComparison]
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, ← uncurry_eq,
      uncurry_curry, F.map_comp, ← Functor.LaxMonoidal.right_unitality_assoc]
  have hzero : curry' (0 : F.obj A ⟶ F.obj B) = 0 := by
    apply uncurry'_injective
    rw [uncurry'_curry']
    simp only [uncurry', Stacks.MonoidalClosed.uncurry_eq_zero, comp_zero]
  have hz : curry' (F.map f) = 0 ↔ F.map f = 0 := by
    constructor
    · intro h
      apply curry'_injective
      simpa only [hzero] using h
    · intro h
      rw [h, hzero]
  constructor
  · intro h
    apply hz.mp
    rw [← hnat, h]
    simp only [Category.assoc, comp_zero, zero_comp]
  · intro h
    have hz' := hz.mpr h
    apply (cancel_mono ((F.ihomComparison A).app B)).1
    apply (cancel_epi (Functor.LaxMonoidal.ε F)).1
    simpa only [Category.assoc, zero_comp, comp_zero] using hnat.trans hz'

end HodgeAtoms.Stack
