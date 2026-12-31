module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.«def».coeffwise_inner_derivative.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.integrand_derivative
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- The coefficient form of the integrand translation identity: for the lifted
unit from `R`, an abstract normal factor satisfying the translation identity
with root sum `rhoS`, and `J` the corresponding integrand, every `t`-coefficient
derivative in `s` is the `u`-derivative of the corresponding coefficient of
`t * c * e^{-ut} * J` minus `(u/z)` times it, coefficientwise in `u`. -/
@[blueprint "stationary_gaussian_translation.integrand_coefficient"]
theorem stationaryGaussianTranslation_integrandCoefficient {R : Type*} [CommRing R]
    [Algebra ℚ R] (c q : ℚ) (ρs : Polynomial R) (z : Rˣ)
    (NF : PowerSeries (Polynomial R))
    (hρ : Polynomial.derivative ρs = Polynomial.C (algebraMap ℚ R c))
    (hNF : coeffwiseUDerivative NF + PowerSeries.X ^ 2 * PowerSeries.derivative NF =
      -PowerSeries.X *
        (PowerSeries.C (ρs * Polynomial.C (((z⁻¹ : Rˣ) : R))) +
          PowerSeries.C (algebraMap ℚ (Polynomial R) (q / 2))) * NF) :
    ∀ k i : ℕ,
      Polynomial.derivative
          ((PowerSeries.coeff k
            (weightedStationaryIntegrand c q ρs
              (Units.map Polynomial.C.toMonoidHom z) NF 0 1)).coeff i) =
        (Polynomial.derivative
            (PowerSeries.coeff k
              (PowerSeries.X *
                (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) c)) *
                  PowerSeries.rescale (-Polynomial.X)
                      (PowerSeries.exp (Polynomial (Polynomial R))) *
                  weightedStationaryIntegrand c q ρs
                    (Units.map Polynomial.C.toMonoidHom z) NF 0 1))) -
          Polynomial.C (Polynomial.C (((z⁻¹ : Rˣ) : R))) *
            (Polynomial.X *
              PowerSeries.coeff k
                (PowerSeries.X *
                  (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) c)) *
                    PowerSeries.rescale (-Polynomial.X)
                        (PowerSeries.exp (Polynomial (Polynomial R))) *
                    weightedStationaryIntegrand c q ρs
                      (Units.map Polynomial.C.toMonoidHom z) NF 0 1)))).coeff i := by
  classical
  set zS : (Polynomial R)ˣ := Units.map Polynomial.C.toMonoidHom z with hzSdef
  set Eu : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R)))
    with hEudef
  set cC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) c)) with hcCdef
  set zinvC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C (Polynomial.C (((z⁻¹ : Rˣ) : R)))) with hzinvCdef
  set J : PowerSeries (Polynomial (Polynomial R)) :=
    weightedStationaryIntegrand c q ρs zS NF 0 1 with hJdef
  set W : PowerSeries (Polynomial (Polynomial R)) := cC * Eu * J with hWdef
  set Qser : PowerSeries (Polynomial (Polynomial R)) := PowerSeries.X * W with hQserdef
  have hzInvEq : (((zS⁻¹ : (Polynomial R)ˣ) : Polynomial R)) =
      Polynomial.C (((z⁻¹ : Rˣ) : R)) := by simp [hzSdef]
  have hzInv0' : Polynomial.derivative ((((zS⁻¹ : (Polynomial R)ˣ) : Polynomial R))) = 0 := by
    rw [hzInvEq]
    simp
  have hNF' : coeffwiseUDerivative NF + PowerSeries.X ^ 2 * PowerSeries.derivative NF =
      -PowerSeries.X * (PowerSeries.C (ρs * (((zS⁻¹ : (Polynomial R)ˣ) : Polynomial R))) +
        PowerSeries.C (algebraMap ℚ (Polynomial R) (q / 2))) * NF := by
    rw [hzInvEq]
    exact hNF
  have hser := stationaryGaussianTranslation_integrandDerivative c q ρs zS NF hρ hzInv0' hNF'
  have hzcross : PowerSeries.C (Polynomial.C ((((zS⁻¹ : (Polynomial R)ˣ) : Polynomial R)))) =
      zinvC := by
    simp only [hzInvEq, ← hzinvCdef]
  have hcC0 : coeffwiseUDerivative cC = 0 := by
    rw [hcCdef, coeffwiseUDerivative_C]
    simp only [Polynomial.derivative_C, map_zero]
  have hW : coeffwiseUDerivative W = cC * coeffwiseUDerivative (Eu * J) := by
    have hW2 : W = cC * (Eu * J) := by rw [hWdef]; ring
    rw [hW2, coeffwiseUDerivative_mul, hcC0]
    simp
  have hser2 : coeffwiseInnerDerivative J =
      PowerSeries.X * (coeffwiseUDerivative W -
        zinvC * (PowerSeries.C Polynomial.X * W)) := by
    rw [hser, hzcross, hW, hWdef]
    ring
  have hQderiv : ∀ k : ℕ, Polynomial.derivative (PowerSeries.coeff k Qser) =
      PowerSeries.coeff k (PowerSeries.X * coeffwiseUDerivative W) := by
    intro k
    rw [← coeffwiseUDerivative_coeff, hQserdef, coeffwiseUDerivative_mul,
      coeffwiseUDerivative_X, zero_mul, zero_add]
  have hQmul : ∀ k : ℕ, PowerSeries.coeff k
        (zinvC * (PowerSeries.C Polynomial.X * W)) =
      Polynomial.C (Polynomial.C (((z⁻¹ : Rˣ) : R))) *
        (Polynomial.X * PowerSeries.coeff k W) := by
    intro k
    rw [hzinvCdef, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have hQ0 : PowerSeries.coeff 0 Qser = 0 := by
    rw [hQserdef, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  intro k i
  rcases k with _ | m
  · have h2 := congrArg
      (fun G : PowerSeries (Polynomial (Polynomial R)) => (PowerSeries.coeff 0 G).coeff i)
      hser2
    have hL : Polynomial.derivative ((PowerSeries.coeff 0 J).coeff i) =
        ((PowerSeries.coeff 0 (coeffwiseInnerDerivative J)).coeff i) :=
      (coeffwiseInnerDerivative_coeff_coeff J 0 i).symm
    have hX0 : PowerSeries.coeff 0
        (PowerSeries.X * (coeffwiseUDerivative W -
          zinvC * (PowerSeries.C Polynomial.X * W))) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [map_mul, PowerSeries.constantCoeff_X, zero_mul]
    rw [hL, h2, hX0, hQ0]
    simp
  · have h2 := congrArg
      (fun G : PowerSeries (Polynomial (Polynomial R)) =>
        (PowerSeries.coeff (m + 1) G).coeff i) hser2
    rw [PowerSeries.coeff_succ_X_mul] at h2
    have hL : Polynomial.derivative ((PowerSeries.coeff (m + 1) J).coeff i) =
        ((PowerSeries.coeff (m + 1) (coeffwiseInnerDerivative J)).coeff i) :=
      (coeffwiseInnerDerivative_coeff_coeff J (m + 1) i).symm
    have hQm : PowerSeries.coeff (m + 1) Qser = PowerSeries.coeff m W := by
      rw [hQserdef, PowerSeries.coeff_succ_X_mul]
    rw [hL, h2, Polynomial.coeff_sub, hQderiv (m + 1), PowerSeries.coeff_succ_X_mul,
      hQm, ← hQmul m]
    simp only [map_sub, Polynomial.coeff_sub]

end HodgeAtoms
