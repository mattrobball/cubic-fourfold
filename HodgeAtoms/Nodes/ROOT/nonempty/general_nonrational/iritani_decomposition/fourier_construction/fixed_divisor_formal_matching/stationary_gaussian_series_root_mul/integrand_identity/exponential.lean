module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».coeffwise_u_derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
import HodgeAtoms.Nodes.«def».coeffwise_u_derivative.api
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- The pure exponential identity behind Gaussian integration by parts: with
`φ = ∑_(k ≥ 1) (k+1)/(k+2)! u^(k+2) t^k` and `q = t - u t² / 2`,
`u q + q ∂_u φ + (t³ / 2) ∂_t φ = e^(u t) - 1`. -/
@[blueprint "stationary_gaussian_series_root_mul.integrand_identity.exponential"]
theorem stationaryGaussianSeries_rootMul_exponentialIdentity {R : Type*} [CommRing R]
    [Algebra ℚ R] :
    PowerSeries.C Polynomial.X * (PowerSeries.X - PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2)) * Polynomial.X) *
        PowerSeries.X ^ 2) + (PowerSeries.X - PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2)) * Polynomial.X) *
        PowerSeries.X ^ 2) * coeffwiseUDerivative (PowerSeries.mk fun k =>
        if k = 0 then 0 else
          Polynomial.monomial (k + 2) (algebraMap ℚ R
            (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) : PowerSeries (Polynomial R)) +
        PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2))) * PowerSeries.X ^ 3 *
          PowerSeries.derivative (R := Polynomial R) (PowerSeries.mk fun k =>
        if k = 0 then 0 else
          Polynomial.monomial (k + 2) (algebraMap ℚ R
            (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) : PowerSeries (Polynomial R)) =
      PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) - 1 := by
  refine PowerSeries.ext fun k => ?_
  rcases k with _ | _ | _ | k <;>
    simp only [mul_sub, sub_mul, add_mul, mul_assoc, map_add, map_sub, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul,
      coeffwiseUDerivative_coeff, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_X, PowerSeries.coeff_one,
      Polynomial.derivative_monomial] <;>
    norm_num
  · rw [show (Polynomial.X * (Polynomial.C (algebraMap ℚ R (1 / 2)) * Polynomial.X) :
        Polynomial R) = Polynomial.C (algebraMap ℚ R (1 / 2)) * Polynomial.X ^ 2 by ring,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← neg_mul, ← map_neg, ← map_ofNat (algebraMap ℚ R) 3,
      ← map_mul, ← add_mul, ← map_add]
    congr 2
    rw [← map_neg, ← map_add]
    congr 1
    norm_num [Nat.factorial]
  · rw [show ((k : Polynomial R) + 1) = Polynomial.C ((k : R) + 1) by simp,
      Polynomial.monomial_mul_C, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      show k + 1 + 2 = k + 1 + 1 + 1 by ring, show k + 2 + 1 = k + 1 + 1 + 1 by ring,
      show k + 3 = k + 1 + 1 + 1 by ring]
    have key : algebraMap ℚ R (((k : ℚ) + 2 + 1) / ((k + 2 + 2).factorial : ℚ)) *
          ((k : R) + 3 + 1) -
        algebraMap ℚ R (1 / 2 * (((k : ℚ) + 1 + 1) / ((k + 1 + 1 + 1).factorial : ℚ))) *
          ((k : R) + 2 + 1) +
        algebraMap ℚ R (1 / 2) *
          (algebraMap ℚ R (((k : ℚ) + 1 + 1) / ((k + 1 + 1 + 1).factorial : ℚ)) * ((k : R) + 1)) =
        algebraMap ℚ R (((k + 1 + 1 + 1).factorial : ℚ))⁻¹ := by
      simp only [← map_natCast (algebraMap ℚ R), ← map_one (algebraMap ℚ R),
        ← map_ofNat (algebraMap ℚ R), ← map_mul, ← map_add, ← map_sub]
      congr 1
      rw [show k + 2 + 2 = (k + 1 + 1 + 1) + 1 by ring, Nat.factorial_succ (k + 1 + 1 + 1)]
      push_cast
      field_simp
      ring
    have key' := congrArg (fun r => Polynomial.C r * Polynomial.X ^ (k + 1 + 1 + 1)) key
    simp only [map_mul, map_sub, map_add, map_natCast, map_one, map_ofNat] at key' ⊢
    linear_combination key'

end HodgeAtoms
