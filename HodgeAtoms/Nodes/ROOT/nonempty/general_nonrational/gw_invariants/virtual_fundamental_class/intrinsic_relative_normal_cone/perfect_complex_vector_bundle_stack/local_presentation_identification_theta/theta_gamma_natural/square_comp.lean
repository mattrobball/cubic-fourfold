module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Two commuting squares of a category glue into the commuting square of their
composite maps. -/
theorem commutingSquareComp {C : Type*} [Category C] {A A' B B' D D' : C}
    {a : A' ⟶ A} {b : B' ⟶ B} {c : D' ⟶ D}
    {φ : A ⟶ B} {ψ : B ⟶ D} {φ' : A' ⟶ B'} {ψ' : B' ⟶ D'}
    (h1 : a ≫ φ = φ' ≫ b) (h2 : b ≫ ψ = ψ' ≫ c) :
    a ≫ (φ ≫ ψ) = (φ' ≫ ψ') ≫ c := by
  rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]

end HodgeAtoms
