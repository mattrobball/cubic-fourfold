module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Discrete.Basic

public section

namespace HodgeAtoms

open CategoryTheory

attribute [local instance] CategoryTheory.uliftCategory

/-- Any two parallel arrows of a lifted discrete category are equal. -/
@[blueprint "ulift_discrete_hom_subsingleton"]
theorem uliftDiscrete_hom_subsingleton {α : Type*} {a b : ULift (Discrete α)}
    (h₁ h₂ : a ⟶ b) : h₁ = h₂ := by
  rcases h₁ with ⟨h₁⟩
  rcases h₂ with ⟨h₂⟩
  rfl

end HodgeAtoms
