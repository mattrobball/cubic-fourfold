module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Polynomial.Derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_root_mul.integrand_identity
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
public import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments

public section

namespace HodgeAtoms

/-- Gaussian integration by parts applied to the one-root integrand: with `J` the integrand for
normalization exponent `N` and power-series part `P`, the truncated Gaussian moment sum (variance
`z`) of each `t`-coefficient of `(e^(u t) - 1) J + t² ((z / 2) t ∂_t J + (z N + ρ) J)` vanishes. -/
@[blueprint "stationary_gaussian_series_root_mul.moment_identity"]
theorem stationaryGaussianSeries_rootMul_momentIdentity {R : Type*} [CommRing R] [Algebra ℚ R]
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
    ∀ k : ℕ, ∑ n ∈ Finset.range ((PowerSeries.coeff k Ω).natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments
          ((PowerSeries.coeff k Ω : Polynomial R) : PowerSeries R)) * (z : R) ^ n = 0 := by
  have hid := stationaryGaussianSeries_rootMul_integrandIdentity w ρ z N P
  intro c m x zInv logRemainder halfPower stirling normalFactor u exp inverseCoordinate phase
    exponent J Q Ω k
  rw [← hid k]
  exact formalGaussianStationaryMoments_sum_ibp (z : R) _

end HodgeAtoms
