module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Polynomial.Derivative
import HodgeAtoms.Nodes.«def».coeffwise_u_derivative.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_root_mul.integrand_identity.normal_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_root_mul.integrand_identity.exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_root_mul.integrand_identity.exponential

public section

namespace HodgeAtoms

/-- Integrand identity behind Gaussian integration by parts for the one-root stationary
Gaussian series. Let `J(t, u)` be the integrand with normalization exponent `N` and power-series
part `P`, and put `Q = (t - u t² / 2) J`. Then, coefficientwise in `t`,
`u Q - z ∂_u Q = (e^(u t) - 1) J + t² ((z / 2) t ∂_t J + (z N + ρ) J)`. -/
@[blueprint "stationary_gaussian_series_root_mul.integrand_identity"]
theorem stationaryGaussianSeries_rootMul_integrandIdentity {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) (N : ℤ) (P : PowerSeries R) :
    let c := (w : ℚ)
    let m : ℤ := N
    let x : PowerSeries R := PowerSeries.X
    let zInv : R := ↑(z⁻¹ : Rˣ)
    let logRemainder : PowerSeries ℚ := PowerSeries.mk fun k =>
      if k = 0 then 0 else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))
    let halfPower := PowerSeries.binomialSeries R (-1 / 2 : ℚ)
    let stirling : PowerSeries R → PowerSeries R :=
      fun a => PowerSeries.subst a bernoulliStirlingStationaryExpansion
    let normalFactor : PowerSeries R := ∏ _i : Unit,
      let aInv := PowerSeries.C (algebraMap ℚ R (↑(w⁻¹) : ℚ)) * x
      let y := PowerSeries.C ρ * aInv
      let rootPhase := PowerSeries.C (-ρ * zInv) * PowerSeries.subst y logRemainder
      PowerSeries.subst rootPhase (PowerSeries.exp R) *
        PowerSeries.subst y halfPower *
        stirling (PowerSeries.C (z : R) * aInv * PowerSeries.invOfUnit (1 + y) 1)
    let u : Polynomial R := Polynomial.X
    let exp := PowerSeries.exp (Polynomial R)
    let inverseCoordinate : PowerSeries (Polynomial R) :=
      PowerSeries.C (Polynomial.C (algebraMap ℚ R c)) * PowerSeries.X ^ 2 *
        PowerSeries.rescale (-u) exp
    let phase : PowerSeries (Polynomial R) := PowerSeries.mk fun k =>
      if k = 0 then 0 else
        Polynomial.monomial (k + 2) (algebraMap ℚ R
          (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ)))
    let exponent := algebraMap ℚ R (1 - (1 : ℚ) / 2 - (m : ℚ)) -
      (ρ) * zInv
    let J : PowerSeries (Polynomial R) :=
      PowerSeries.subst (PowerSeries.C (Polynomial.C (-zInv)) * phase) exp *
        PowerSeries.rescale (Polynomial.C exponent * u) exp *
        PowerSeries.subst inverseCoordinate (normalFactor * P)
    let Q : PowerSeries (Polynomial R) :=
      (PowerSeries.X - PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2)) * Polynomial.X) *
        PowerSeries.X ^ 2) * J
    let Ω : PowerSeries (Polynomial R) :=
      (PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) - 1) * J +
        PowerSeries.X ^ 2 *
          (PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2) * (z : R))) *
              (PowerSeries.X * PowerSeries.derivative (R := Polynomial R) J) +
            PowerSeries.C (Polynomial.C ((z : R) * (N : R) + ρ)) * J)
    ∀ k : ℕ, Polynomial.X * PowerSeries.coeff k Q -
        Polynomial.C (z : R) * Polynomial.derivative (PowerSeries.coeff k Q) =
      PowerSeries.coeff k Ω := by
  intro c m x zInv logRemainder halfPower stirling normalFactor u exp inverseCoordinate phase
    exponent J Q Ω
  have hser : PowerSeries.C Polynomial.X * Q -
      PowerSeries.C (Polynomial.C (z : R)) * coeffwiseUDerivative Q = Ω := by
    have hph0 : PowerSeries.constantCoeff (PowerSeries.C (Polynomial.C (-zInv)) * phase) = 0 := by
      simp [phase]
    have hic0 : PowerSeries.constantCoeff inverseCoordinate = 0 := by
      show PowerSeries.constantCoeff (_ * PowerSeries.X ^ 2 * _) = 0
      rw [map_mul, map_mul, map_pow]
      erw [PowerSeries.constantCoeff_X]
      rw [zero_pow two_ne_zero, mul_zero, zero_mul]
    have hA := coeffwiseUDerivative_subst_exp _ hph0
    have hAt := PowerSeries.derivative_subst (f := PowerSeries.exp (Polynomial R))
      (PowerSeries.HasSubst.of_constantCoeff_zero hph0)
    rw [PowerSeries.derivative_exp] at hAt
    have hC := stationaryGaussianSeries_rootMul_normalFactorRelation (R := R) c (normalFactor * P)
    have hB := coeffwiseUDerivative_rescale_exp (R := R) exponent
    have hBt := coeffwiseUDerivative_derivative_rescale_exp (R := R)
      (Polynomial.C exponent * Polynomial.X)
    have hE := stationaryGaussianSeries_rootMul_exponentialIdentity (R := R)
    have hb := stationaryGaussianSeries_rootMul_exponentCancellation ρ z N
    dsimp only at hb
    have hZ : (PowerSeries.C (Polynomial.C (z : R)) * PowerSeries.C (Polynomial.C (-zInv)) :
        PowerSeries (Polynomial R)) = -1 := by
      rw [← map_mul, ← map_mul, mul_neg]
      simp [zInv]
    have h12 : (PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2))) * 2 :
        PowerSeries (Polynomial R)) = 1 := by
      have : (2 : PowerSeries (Polynomial R)) = PowerSeries.C (Polynomial.C (algebraMap ℚ R 2)) := by
        rw [map_ofNat, map_ofNat, map_ofNat]
      rw [this, ← map_mul, ← map_mul, ← map_mul]
      norm_num
    simp only [Q, Ω, J, u, exp, inverseCoordinate, phase, exponent, m, zInv] at ⊢
    simp only [zInv] at hZ
    try simp only [u, exp, inverseCoordinate, phase, exponent, m, zInv] at hA
    try simp only [u, exp, inverseCoordinate, phase, exponent, m, zInv] at hAt
    try simp only [u, exp, inverseCoordinate, phase, exponent, m, zInv] at hB
    try simp only [u, exp, inverseCoordinate, phase, exponent, m, zInv] at hBt
    try simp only [u, exp, inverseCoordinate, phase, exponent, m] at hC
    simp only [coeffwiseUDerivative_mul, coeffwiseUDerivative_sub, coeffwiseUDerivative_X,
      coeffwiseUDerivative_X_pow, coeffwiseUDerivative_C, Polynomial.derivative_C,
      Polynomial.derivative_mul, Polynomial.derivative_X, hA, hB, Derivation.leibniz,
      smul_eq_mul, hAt, hBt, PowerSeries.derivative_C, map_zero, zero_mul, mul_zero, add_zero,
      zero_add, mul_one] at ⊢
    simp only [map_mul] at hb hE ⊢
    set A := PowerSeries.subst (PowerSeries.C (Polynomial.C (-(↑(z⁻¹ : Rˣ) : R))) * (PowerSeries.mk fun k =>
        if k = 0 then 0 else
          Polynomial.monomial (k + 2) (algebraMap ℚ R
            (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) : PowerSeries (Polynomial R)))
      (PowerSeries.exp (Polynomial R)) with hAdef
    set Cc := PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ R c)) *
      PowerSeries.X ^ 2 * PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial R)))
      (normalFactor * P) with hCdef
    set B := PowerSeries.rescale (Polynomial.C (algebraMap ℚ R (1 - 1 / 2 - (N : ℚ)) -
      ρ * (↑(z⁻¹ : Rˣ) : R)) * Polynomial.X) (PowerSeries.exp (Polynomial R)) with hBdef
    set Dφ := coeffwiseUDerivative (PowerSeries.mk fun k =>
        if k = 0 then 0 else
          Polynomial.monomial (k + 2) (algebraMap ℚ R
            (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) : PowerSeries (Polynomial R)) with hDφ
    set dφ := PowerSeries.derivative (R := Polynomial R) (PowerSeries.mk fun k =>
        if k = 0 then 0 else
          Polynomial.monomial (k + 2) (algebraMap ℚ R
            (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) : PowerSeries (Polynomial R)) with hdφ
    set Z := (PowerSeries.C (Polynomial.C (z : R)) : PowerSeries (Polynomial R)) with hZdef
    set h := (PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2))) :
      PowerSeries (Polynomial R)) with hhdef
    set q := (PowerSeries.X - h * PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 :
      PowerSeries (Polynomial R)) with hqdef
    have h12' : h * PowerSeries.C (2 : Polynomial R) = 1 := by
      rw [show PowerSeries.C (2 : Polynomial R) = 2 from map_ofNat _ 2]
      exact h12
    linear_combination (A * B * Cc) * hE + (A * B * Cc) * hb +
      (-(q * Dφ + PowerSeries.X ^ 3 * h * dφ) * (A * B * Cc)) * hZ +
      (-(Z * PowerSeries.X * h * A * B)) * hC +
      (Z * PowerSeries.X * A * B * coeffwiseUDerivative Cc) * h12'
  intro k
  rw [← hser, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeffwiseUDerivative_coeff]

end HodgeAtoms
