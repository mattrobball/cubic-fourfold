module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import Mathlib.RingTheory.PowerSeries.Derivative
import HodgeAtoms.Nodes.«def».coeffwise_u_derivative.api
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_root_mul.integrand_identity.normal_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_root_mul.integrand_identity.exponential
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- Gaussian integration by parts for the stationary integrand of any finite family of roots.
Let `J(t, u)` be the integrand with weight sum `c`, number of roots `q`, root sum `ρ`,
normalization exponent `N` and power-series part `P`. The truncated Gaussian moment sum
(variance `z`) of each `t`-coefficient of
`(e^(u t) - 1) J + t² ((z / 2) t ∂_t J + (z (N + (q - 1) / 2) + ρ) J)` vanishes. -/
@[blueprint "weighted_stationary_series_inverse_variable_mul.integrand_identity"]
theorem weightedStationaryIntegrand_momentIdentity {R : Type*} [CommRing R] [Algebra ℚ R]
    (c q : ℚ) (ρ : R) (z : Rˣ) (NF : PowerSeries R) (N : ℤ) (P : PowerSeries R) (k : ℕ) :
    let J := weightedStationaryIntegrand c q ρ z NF N P
    let Ω : PowerSeries (Polynomial R) :=
      (PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) - 1) * J +
        PowerSeries.X ^ 2 *
          (PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2) * (z : R))) *
              (PowerSeries.X * PowerSeries.derivative (R := Polynomial R) J) +
            PowerSeries.C (Polynomial.C ((z : R) * algebraMap ℚ R ((N : ℚ) + (q - 1) / 2) + ρ)) * J)
    ∑ n ∈ Finset.range ((PowerSeries.coeff k Ω).natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments
          ((PowerSeries.coeff k Ω : Polynomial R) : PowerSeries R)) * (z : R) ^ n = 0 := by
  intro J Ω
  set h : PowerSeries (Polynomial R) := PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2)))
    with hh
  set Z : PowerSeries (Polynomial R) := PowerSeries.C (Polynomial.C (z : R)) with hZ
  set Zi : PowerSeries (Polynomial R) := PowerSeries.C (Polynomial.C (-(↑(z⁻¹ : Rˣ) : R))) with hZi
  set U : PowerSeries (Polynomial R) := PowerSeries.C Polynomial.X with hU
  set φ : PowerSeries (Polynomial R) := PowerSeries.mk fun k =>
    if k = 0 then 0 else
      Polynomial.monomial (k + 2) (algebraMap ℚ R
        (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) with hφ
  set e : R := algebraMap ℚ R (1 - q / 2 - (N : ℚ)) - ρ * ↑(z⁻¹ : Rˣ) with he
  set A := PowerSeries.subst (Zi * φ) (PowerSeries.exp (Polynomial R)) with hA
  set B := PowerSeries.rescale (Polynomial.C e * Polynomial.X) (PowerSeries.exp (Polynomial R))
    with hB
  set D := PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ R c)) *
    PowerSeries.X ^ 2 * PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial R)))
    (NF * P) with hD
  have hJ : J = A * B * D := weightedStationaryIntegrand_eq c q ρ z NF N P
  set a : R := (z : R) * algebraMap ℚ R ((N : ℚ) + (q - 1) / 2) + ρ with ha
  set G : PowerSeries (Polynomial R) := (PowerSeries.X - h * U * PowerSeries.X ^ 2) * J with hG
  have h2 : h * 2 = 1 := by
    have : (2 : PowerSeries (Polynomial R)) =
        PowerSeries.C (Polynomial.C (algebraMap ℚ R 2)) := by simp only [map_ofNat]
    rw [hh, this, ← map_mul, ← map_mul, ← map_mul]
    norm_num
  have hZZ : Z * Zi = -1 := by
    rw [hZ, hZi, ← map_mul, ← map_mul, mul_neg, Units.mul_inv]
    simp
  have hφ0 : PowerSeries.constantCoeff (Zi * φ) = 0 := by simp [hφ]
  have hze : (z : R) * e = algebraMap ℚ R (1 / 2) * (z : R) - a := by
    have hzi : (z : R) * ↑(z⁻¹ : Rˣ) = 1 := Units.mul_inv z
    have hq : algebraMap ℚ R (1 - q / 2 - (N : ℚ)) =
        algebraMap ℚ R (1 / 2) - algebraMap ℚ R ((N : ℚ) + (q - 1) / 2) := by
      rw [← map_sub]
      congr 1
      ring
    rw [he, ha, hq]
    linear_combination (-ρ) * hzi
  have hZe : Z * PowerSeries.C (Polynomial.C e) =
      h * Z - PowerSeries.C (Polynomial.C a) := by
    rw [hZ, hh, ← map_mul, ← map_mul, hze]
    simp only [map_mul, map_sub]
  have dmul : ∀ a b : PowerSeries (Polynomial R),
      PowerSeries.derivative (R := Polynomial R) (a * b) =
        a * PowerSeries.derivative (R := Polynomial R) b +
          b * PowerSeries.derivative (R := Polynomial R) a := by
    intro a b
    simp only [Derivation.leibniz, smul_eq_mul]
  -- derivatives of the three factors
  have hAu : coeffwiseUDerivative A = coeffwiseUDerivative (Zi * φ) * A :=
    coeffwiseUDerivative_subst_exp _ hφ0
  have hAt : PowerSeries.derivative (R := Polynomial R) A =
      A * PowerSeries.derivative (R := Polynomial R) (Zi * φ) := by
    have := PowerSeries.derivative_subst (f := PowerSeries.exp (Polynomial R))
      (PowerSeries.HasSubst.of_constantCoeff_zero hφ0)
    rwa [PowerSeries.derivative_exp] at this
  have hBu := coeffwiseUDerivative_rescale_exp (R := R) e
  have hBt := coeffwiseUDerivative_derivative_rescale_exp (R := R)
    (Polynomial.C e * Polynomial.X)
  have hDr := stationaryGaussianSeries_rootMul_normalFactorRelation (R := R) c (NF * P)
  have hE := stationaryGaussianSeries_rootMul_exponentialIdentity (R := R)
  rw [← hB] at hBu hBt
  rw [← hD, ← hU] at hDr
  rw [← hφ] at hE
  simp only [map_mul] at hE
  rw [← hU, ← hh] at hE
  have hφu : coeffwiseUDerivative (Zi * φ) = Zi * coeffwiseUDerivative φ := by
    rw [coeffwiseUDerivative_mul, hZi, coeffwiseUDerivative_C, Polynomial.derivative_C]
    simp
  have hφt : PowerSeries.derivative (R := Polynomial R) (Zi * φ) =
      Zi * PowerSeries.derivative (R := Polynomial R) φ := by
    rw [dmul, hZi, PowerSeries.derivative_C, mul_zero, add_zero]
  rw [hφu] at hAu
  rw [hφt] at hAt
  have hC2 : (PowerSeries.C (2 : Polynomial R) : PowerSeries (Polynomial R)) = 2 := map_ofNat _ 2
  rw [hC2] at hDr
  have hser : U * G - Z * coeffwiseUDerivative G = Ω := by
    have hhu : coeffwiseUDerivative (h * U * PowerSeries.X ^ 2) = h * PowerSeries.X ^ 2 := by
      rw [coeffwiseUDerivative_mul, coeffwiseUDerivative_mul, coeffwiseUDerivative_X_pow, hh, hU,
        coeffwiseUDerivative_C, coeffwiseUDerivative_C, Polynomial.derivative_C,
        Polynomial.derivative_X]
      simp only [map_zero, map_one, zero_mul, mul_zero, add_zero, zero_add, mul_one]
    have hΩ : Ω = (PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) - 1) * J +
        PowerSeries.X ^ 2 * (h * Z * (PowerSeries.X *
          PowerSeries.derivative (R := Polynomial R) J) +
            PowerSeries.C (Polynomial.C a) * J) := by
      rw [hh, hZ, ← map_mul, ← map_mul]
    rw [hΩ, hG, coeffwiseUDerivative_mul, coeffwiseUDerivative_sub, coeffwiseUDerivative_X, hhu,
      hJ, coeffwiseUDerivative_mul, coeffwiseUDerivative_mul, dmul,
      dmul, hAu, hAt, hBu, hBt, map_mul PowerSeries.C]
    rw [← hU]
    set Dφ := coeffwiseUDerivative φ
    set dφ := PowerSeries.derivative (R := Polynomial R) φ
    set Du := coeffwiseUDerivative D
    set Dt := PowerSeries.derivative (R := Polynomial R) D
    set Ec := (PowerSeries.C (Polynomial.C e) : PowerSeries (Polynomial R))
    linear_combination (A * B * D) * hE - (PowerSeries.X ^ 2 * A * B * D) * hZe -
      ((PowerSeries.X - h * U * PowerSeries.X ^ 2) * Dφ + PowerSeries.X ^ 3 * h * dφ) *
        (A * B * D) * hZZ - (Z * PowerSeries.X * h * A * B) * hDr +
      (Z * PowerSeries.X * A * B * Du) * h2
  have hk : PowerSeries.coeff k Ω = Polynomial.X * PowerSeries.coeff k G -
      Polynomial.C (z : R) * Polynomial.derivative (PowerSeries.coeff k G) := by
    rw [← hser, map_sub, hU, hZ, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      coeffwiseUDerivative_coeff]
  rw [hk]
  exact formalGaussianStationaryMoments_sum_ibp (z : R) _

end HodgeAtoms
