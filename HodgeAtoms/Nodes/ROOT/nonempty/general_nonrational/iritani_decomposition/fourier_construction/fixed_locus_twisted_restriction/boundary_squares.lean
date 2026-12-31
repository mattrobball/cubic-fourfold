module

public import Mathlib.CategoryTheory.Preadditive.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] {V S K : C}

/-- A map on the middle object commutes with the two displayed arrows.
The second arrow can be a triangle boundary followed by the obstruction map. -/
def bigJFixed_boundary_squares (b : V ⟶ S) (j : S ⟶ K) (d : V ⟶ V) (e : K ⟶ K) (x : S ⟶ S) : Prop :=
  b ≫ x = d ≫ b ∧ x ≫ j = j ≫ e

end HodgeAtoms.Stack
