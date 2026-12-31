module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import StacksFrontier.CategoryTheory.Monoidal.UnitEndomorphismCentral

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open Stacks.CategoryTheory.MonoidalCategory

namespace HodgeAtoms.Stack

/-- A scalar on the source acts by that same scalar on the internal Hom. -/
theorem bigJFixed_dual_unit {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalClosed C] (a : 𝟙_ C ⟶ 𝟙_ C) (X Z : C) :
    let Y := (ihom X).obj Z
    (pre ((λ_ X).inv ≫ (a ▷ X) ≫ (λ_ X).hom)).app Z =
      (λ_ Y).inv ≫ (a ▷ Y) ≫ (λ_ Y).hom := by
  intro Y
  have slide (A B : C) : (unitEndScalar a).app A ▷ B = A ◁ (unitEndScalar a).app B := by
    apply (cancel_mono (β_ A B).hom).mp
    erw [BraidedCategory.braiding_naturality_left,← unitEndScalar_tensor,
      ← unitEndScalar_tensor,unitEndScalar_naturality]
    rfl
  have act (A : C) : (λ_ A).inv ≫ (a ▷ A) ≫ (λ_ A).hom = (unitEndScalar a).app A := by
    have hs := slide (𝟙_ C) A
    rw [unitEndScalar_unit,← unitEndScalar_tensor] at hs
    rw [hs,unitEndScalar_naturality,Iso.inv_hom_id_assoc]
  rw [act,act]
  apply uncurry_injective
  erw [← Category.id_comp ((pre _).app Z),uncurry_pre_app,slide,
    ← uncurry_natural_left,Category.comp_id]

end HodgeAtoms.Stack
