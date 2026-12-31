module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.heat_extension
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.FieldSimp

public section

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- The sign in Euler normalization combines with the branch root to give the
Novikov character of the center. -/
theorem lambdaPhase_hScalar_zpow (r j : ℕ) (hr : 2 ≤ r) (n : ℤ) :
    (-lambdaPhase r j) ^ (-n) = Complex.exp (hScalar r j * (n : ℂ)) := by
  have hr' : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show r ≠ 1 by omega))
  have he : -lambdaPhase r j = Complex.exp (-hScalar r j) := by
    rw [← neg_one_mul, ← Complex.exp_pi_mul_I, lambdaPhase, ← Complex.exp_add, hScalar]
    congr 1
    push_cast
    field_simp
    ring
  rw [he, ← Complex.exp_intCast_mul, Int.cast_neg, neg_mul_neg, mul_comm]

/-- At zero displacement, the coefficient of heat time to the power b gives
the even Gaussian moment after scaling by the inverse of twice the curvature. -/
theorem heatCoeff_doubleFactorial (b : ℕ) (c : ℂ) :
    ((2 * c)⁻¹) ^ b * heatCoeff 0 b =
      (Nat.doubleFactorial (2 * b - 1) : ℂ) * (c⁻¹) ^ b := by
  have hf : (2 * b).factorial = Nat.doubleFactorial (2 * b) * Nat.doubleFactorial (2 * b - 1) := by
    cases b with
    | zero => rfl
    | succ b =>
      rw [show 2 * (b + 1) = 2 * b + 1 + 1 by omega, Nat.factorial_eq_mul_doubleFactorial]
      rfl
  have hb : (b.factorial : ℂ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  rw [heatCoeff_def, zero_add, hf, Nat.doubleFactorial_two_mul, Nat.factorial_zero,
    Nat.cast_one, one_mul, mul_inv, mul_pow]
  push_cast
  rw [inv_pow (2 : ℂ)]
  field_simp

end HodgeAtoms
