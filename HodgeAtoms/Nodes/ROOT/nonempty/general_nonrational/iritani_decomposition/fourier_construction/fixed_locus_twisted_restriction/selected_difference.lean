module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Retract

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C]
variable {A B X Y Z V : C} [HasBinaryBiproduct X Y] [HasBinaryBiproduct A B]

/-- Projecting a signed difference preserves its sign and the two
restrictions are the projections of the original components. -/
theorem bigJFixed_selected_difference (P : Retract X A) (Q : Retract Y B)
    (R : Retract (X ⊞ Y) (A ⊞ B)) (hi : R.i = biprod.map P.i Q.i)
    (hr : R.r = biprod.map P.r Q.r) (N : Retract V Z) (b : A ⟶ Z) (c : B ⟶ Z) :
    R.i ≫ (biprod.fst ≫ b - biprod.snd ≫ c) ≫ N.r =
      biprod.fst ≫ P.i ≫ b ≫ N.r - biprod.snd ≫ Q.i ≫ c ≫ N.r ∧
    ∀ {D W : C} (T : Retract W D) (a : D ⟶ A ⊞ B),
      (T.i ≫ a ≫ R.r) ≫ biprod.fst = T.i ≫ a ≫ biprod.fst ≫ P.r ∧
      (T.i ≫ a ≫ R.r) ≫ biprod.snd = T.i ≫ a ≫ biprod.snd ≫ Q.r := by
  constructor
  · simp [hi, Preadditive.comp_sub, Preadditive.sub_comp]
  · intro D W T a
    simp [hr]

end HodgeAtoms.Stack
