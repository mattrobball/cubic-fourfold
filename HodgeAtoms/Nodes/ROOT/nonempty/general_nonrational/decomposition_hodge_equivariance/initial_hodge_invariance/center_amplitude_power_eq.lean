module

public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex.api

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

public noncomputable section

namespace HodgeAtoms

/-- The center amplitude power is half of `r` for even `r` and `r` for odd `r`. -/
theorem centerAmplitudePower_eq (r : ℕ) (hr : 2 ≤ r) :
    centerAmplitudePower r hr = if Even r then (r : ℤ) / 2 else (r : ℤ) := by
  rw [centerAmplitudePower_def]
  have hne : (2 : ℤ) * ((r : ℤ) - 1) ≠ 0 := by omega
  by_cases hEven : Even r
  · have hEvenZ : Even (r : ℤ) := (Int.even_natCast r).mpr hEven
    have hram : ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) =
        (r : ℤ) - 1 := by
      rw [ramificationIndex.eq_def]
      rw [if_pos hEvenZ]
      exact Int.toNat_of_nonneg (by omega)
    rw [if_pos hEven, hram]
    exact Int.mul_ediv_mul_of_pos_left (r : ℤ) (2 : ℤ) (by omega)
  · have hOddZ : ¬ Even (r : ℤ) := by
      rw [Int.even_natCast]
      exact hEven
    have hram : ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) =
        2 * ((r : ℤ) - 1) := by
      rw [ramificationIndex.eq_def]
      rw [if_neg hOddZ]
      exact Int.toNat_of_nonneg (by omega)
    rw [if_neg hEven, hram]
    exact Int.mul_ediv_cancel _ hne

end HodgeAtoms
