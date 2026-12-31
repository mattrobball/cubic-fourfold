module

public import Mathlib.CategoryTheory.Triangulated.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [HasShift C ℤ] {A B D Z : C}

/-- Equivariance of both restrictions, the two marked values at the cut,
and the connecting arrow for the same actions. -/
def bigJFixed_cut_squares (l : A ⟶ B) (r : A ⟶ D) (b : B ⟶ Z) (c : D ⟶ Z)
    (δ : Z ⟶ A⟦(1 : ℤ)⟧) (x : A ⟶ A) (d : B ⟶ B) (e : D ⟶ D) (z : Z ⟶ Z) : Prop :=
  x ≫ l = l ≫ d ∧ x ≫ r = r ≫ e ∧ d ≫ b = b ≫ z ∧ e ≫ c = c ≫ z ∧
    z ≫ δ = δ ≫ x⟦(1 : ℤ)⟧'

end HodgeAtoms.Stack
