module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
import all HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient

public section

namespace HodgeAtoms

/-- When `m + e_j` repeats no odd coordinate, the left Fourier coefficient is the sign
`(-1)` to the number of odd letters of `m` before `j` when `j` is odd, times `m j + 1`. -/
theorem fourierLeftBulkCoefficient_of_not_repeated
    {J : Type*} [LinearOrder J] (degree : J → ℤ) (j : J) (m : J →₀ ℕ)
    (h : ¬ ∃ i, Odd (degree i) ∧ 1 < m i + Finsupp.single j 1 i) :
    fourierLeftBulkCoefficient degree j m =
      (-1 : ℤ) ^ (if Odd (degree j) then
        m.sum (fun i n => if i < j ∧ Odd (degree i) then n else 0) else 0) * (m j + 1) := by
  have h' : ¬ ∃ i, Odd (degree i) ∧ 1 < (m + Finsupp.single j (1 : ℕ)) i := by
    rintro ⟨i, hi1, hi2⟩
    rw [Finsupp.add_apply] at hi2
    exact h ⟨i, hi1, hi2⟩
  unfold fourierLeftBulkCoefficient
  dsimp only
  rw [if_neg h']

/-- The left Fourier coefficient is zero when `m + e_j` repeats an odd coordinate. -/
theorem fourierLeftBulkCoefficient_eq_zero_of_repeated_odd
    {J : Type*} [LinearOrder J] (degree : J → ℤ) (j : J) (m : J →₀ ℕ)
    (h : ∃ i, Odd (degree i) ∧ 1 < m i + Finsupp.single j 1 i) :
    fourierLeftBulkCoefficient degree j m = 0 := by
  unfold fourierLeftBulkCoefficient
  dsimp only
  rw [if_pos ?_]
  obtain ⟨i, hi, hlt⟩ := h
  refine ⟨i, hi, ?_⟩
  rw [Finsupp.add_apply]
  exact hlt

open scoped Classical in
/-- Unfolding equation for the left Fourier coefficient. -/
theorem fourierLeftBulkCoefficient_def
    {J : Type*} [LinearOrder J] (degree : J → ℤ) (j : J) (m : J →₀ ℕ) :
    fourierLeftBulkCoefficient degree j m =
      if ∃ i, Odd (degree i) ∧ 1 < m i + Finsupp.single j 1 i then 0
      else (-1 : ℤ) ^ (if Odd (degree j) then
        m.sum (fun i n => if i < j ∧ Odd (degree i) then n else 0) else 0) * ((m j : ℤ) + 1) := by
  unfold fourierLeftBulkCoefficient
  dsimp only [Finsupp.add_apply]
  rfl

end HodgeAtoms
