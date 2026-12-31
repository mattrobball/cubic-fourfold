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

/-- The normal factor composed with `x = c t² e^(-u t)` satisfies `(2 - u t) ∂_u C = -t² ∂_t C`. -/
@[blueprint "stationary_gaussian_series_root_mul.integrand_identity.normal_factor"]
theorem stationaryGaussianSeries_rootMul_normalFactorRelation {R : Type*} [CommRing R]
    [Algebra ℚ R] (c : ℚ) (F : PowerSeries R) :
    (PowerSeries.C (2 : Polynomial R) - PowerSeries.C Polynomial.X * PowerSeries.X) *
        coeffwiseUDerivative (PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ R c)) * PowerSeries.X ^ 2 *
          PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial R))) F) =
      -(PowerSeries.X ^ 2 * PowerSeries.derivative (R := Polynomial R)
        (PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ R c)) * PowerSeries.X ^ 2 *
          PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial R))) F)) := by
  have hE : (-Polynomial.X : Polynomial R) = Polynomial.C (-1 : R) * Polynomial.X := by simp
  have hic : PowerSeries.constantCoeff (PowerSeries.C (Polynomial.C (algebraMap ℚ R c)) * PowerSeries.X ^ 2 *
          PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial R))) = 0 := by simp
  rw [coeffwiseUDerivative_subst F _ hic, coeffwiseUDerivative_derivative_subst F _ hic,
    coeffwiseUDerivative_mul, coeffwiseUDerivative_mul, coeffwiseUDerivative_C,
    Polynomial.derivative_C, coeffwiseUDerivative_X_pow, hE, coeffwiseUDerivative_rescale_exp]
  simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_C,
    PowerSeries.derivative_X_pow, coeffwiseUDerivative_derivative_rescale_exp, map_neg, map_one]
  simp only [map_zero, mul_zero, zero_mul, add_zero, zero_add, map_mul, map_neg, map_one,
    Polynomial.C_neg, Polynomial.C_1, PowerSeries.derivative_X_sq]
  ring

end HodgeAtoms
