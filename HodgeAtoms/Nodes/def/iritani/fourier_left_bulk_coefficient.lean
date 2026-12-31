module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Basic

public noncomputable section

namespace HodgeAtoms

/-- The integer multiplier of the left derivative at a bulk monomial. -/
@[blueprint "fourier_left_bulk_coefficient"]
def fourierLeftBulkCoefficient {J : Type*} [LinearOrder J] (degree : J → ℤ)
    (j : J) (m : J →₀ ℕ) : ℤ := by
  classical
  let next := m + Finsupp.single j 1
  let sign := if Odd (degree j) then
    m.sum (fun i n => if i < j ∧ Odd (degree i) then n else 0) else 0
  exact if ∃ i, Odd (degree i) ∧ 1 < next i then 0 else (-1 : ℤ) ^ sign * (m j + 1)

end HodgeAtoms
