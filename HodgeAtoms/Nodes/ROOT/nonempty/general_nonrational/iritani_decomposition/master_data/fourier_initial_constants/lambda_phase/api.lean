module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- The phase of the center Gaussian is a root of order `r - 1` of `(-1) ^ r`. -/
theorem lambdaPhase_pow (r j : ℕ) (hr : 2 ≤ r) : lambdaPhase r j ^ (r - 1) = (-1) ^ r := by
  have hr' : ((r : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show r ≠ 1 by omega))
  have hcast : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have harg : ((r - 1 : ℕ) : ℂ) * (Complex.ofReal
      (-2 * Real.pi * (((j : ℝ) + (r : ℝ) / 2) / ((r : ℝ) - 1))) * Complex.I) =
      -((j : ℤ) * (2 * Real.pi * Complex.I) + (r : ℕ) * (Real.pi * Complex.I)) := by
    rw [hcast]
    push_cast
    field_simp
  rw [lambdaPhase, ← Complex.exp_natCast_mul, harg, Complex.exp_neg, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_natCast_mul, Complex.exp_pi_mul_I,
    ← inv_pow, inv_neg_one]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
