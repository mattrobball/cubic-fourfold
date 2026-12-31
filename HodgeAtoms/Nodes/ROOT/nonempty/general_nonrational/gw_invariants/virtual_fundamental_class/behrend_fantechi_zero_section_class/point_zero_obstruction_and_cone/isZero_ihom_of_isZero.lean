module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

public section

namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- In a braided closed monoidal category with zero morphisms, the internal Hom out of a zero
object is a zero object. -/
@[blueprint "is_zero_ihom_of_is_zero"]
theorem isZero_ihom_of_isZero {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [MonoidalClosed C] [HasZeroMorphisms C] {A : C} (hA : IsZero A) (B : C) :
    IsZero ((ihom A).obj B) := by
  rw [IsZero.iff_id_eq_zero]
  apply MonoidalClosed.uncurry_injective
  rw [← cancel_epi (β_ ((ihom A).obj B) A).hom]
  exact MonoidalClosed.curry_injective (hA.eq_of_src _ _)

end HodgeAtoms
