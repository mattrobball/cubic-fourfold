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

/-- Cancellation of the terms carrying the exponent `1/2 - N - ρ/z`. -/
@[blueprint "stationary_gaussian_series_root_mul.integrand_identity.exponent"]
theorem stationaryGaussianSeries_rootMul_exponentCancellation {R : Type*} [CommRing R]
    [Algebra ℚ R] (ρ : R) (z : Rˣ) (N : ℤ) :
    let e : R := algebraMap ℚ R (1 - (1 : ℚ) / 2 - (N : ℚ)) - ρ * ↑(z⁻¹ : Rˣ)
    PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2) * (z : R))) * PowerSeries.X ^ 2 -
        PowerSeries.C (Polynomial.C (z : R)) * (PowerSeries.X - PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2)) * Polynomial.X) *
        PowerSeries.X ^ 2) *
          (PowerSeries.C (Polynomial.C e) * PowerSeries.X) =
      PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2) * (z : R))) * PowerSeries.X ^ 2 *
          (PowerSeries.X * PowerSeries.C (Polynomial.C e * Polynomial.X)) +
        PowerSeries.X ^ 2 * PowerSeries.C (Polynomial.C ((z : R) * (N : R) + ρ)) := by
  intro e
  have hz : (z : R) * ↑(z⁻¹ : Rˣ) = 1 := Units.mul_inv z
  have h2 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have hze : (z : R) * e = algebraMap ℚ R (1 / 2) * (z : R) - ((z : R) * (N : R) + ρ) := by
    simp only [e, map_sub, map_one, map_intCast]
    rw [show algebraMap ℚ R (1 / 2) = algebraMap ℚ R ((1 : ℚ) / 2) from rfl]
    linear_combination (-ρ) * hz - (z : R) * h2
  have key : ∀ a : R, PowerSeries.C (Polynomial.C a) =
      (PowerSeries.C (Polynomial.C a) : PowerSeries (Polynomial R)) := fun _ => rfl
  simp only [map_mul, map_add, map_sub]
  have hze' : PowerSeries.C (Polynomial.C (z : R)) * PowerSeries.C (Polynomial.C e) =
      (PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2))) * PowerSeries.C (Polynomial.C (z : R)) -
        (PowerSeries.C (Polynomial.C (z : R)) * PowerSeries.C (Polynomial.C (N : R)) +
          PowerSeries.C (Polynomial.C ρ)) : PowerSeries (Polynomial R)) := by
    rw [← map_mul, ← map_mul, hze]
    simp only [map_mul, map_add, map_sub]
  linear_combination (-(PowerSeries.X ^ 2 : PowerSeries (Polynomial R))) * hze'

end HodgeAtoms
