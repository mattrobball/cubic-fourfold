module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import all HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul

public section

namespace HodgeAtoms

open scoped Classical in
/-- Unfolding equation for `bulkCrossExp`. -/
theorem bulkCrossExp_def {J : Type*} [LinearOrder J] (theta : J → ℤ) (m₁ m₂ : J →₀ ℕ) :
    bulkCrossExp theta m₁ m₂ =
      m₁.sum fun j n => n * (m₂.sum fun k nk =>
        if Odd (theta j) ∧ Odd (theta k) ∧ k < j then nk else 0) := by
  rfl

open scoped Classical in
/-- Unfolding equation for `bulkBeforeExp`. -/
theorem bulkBeforeExp_def {J : Type*} [LinearOrder J] (theta : J → ℤ) (a : J) (m : J →₀ ℕ) :
    bulkBeforeExp theta a m =
      m.sum fun i n => if i < a ∧ Odd (theta i) then n else 0 := by
  rfl

open scoped Classical in
/-- Unfolding equation for `bulkAfterExp`. -/
theorem bulkAfterExp_def {J : Type*} [LinearOrder J] (theta : J → ℤ) (a : J) (m : J →₀ ℕ) :
    bulkAfterExp theta a m =
      m.sum fun i n => if Odd (theta i) ∧ a < i then n else 0 := by
  rfl

open scoped Classical in
/-- Unfolding equation for `bulkOddExp`. -/
theorem bulkOddExp_def {J : Type*} (theta : J → ℤ) (m : J →₀ ℕ) :
    bulkOddExp theta m =
      m.sum fun i n => if Odd (theta i) then n else 0 := by
  rfl

end HodgeAtoms
