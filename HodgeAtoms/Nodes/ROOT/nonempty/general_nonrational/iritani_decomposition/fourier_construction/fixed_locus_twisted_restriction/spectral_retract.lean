module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Retract

public section

open CategoryTheory

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {X A : C}

/-- The retract on which the difference from the chosen character vanishes,
with invertible difference off this summand. -/
def bigJFixed_spectral_retract (d : A ⟶ A) (P : Retract X A) : Prop :=
  P.i ≫ d = 0 ∧ d ≫ P.r = 0 ∧ IsIso (d + P.r ≫ P.i)

end HodgeAtoms.Stack
