module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
public import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api

public section

namespace HodgeAtoms

/-- Moving one factor of the Laurent variable from the power-series part into the normalization exponent does not change the defining expression of the weighted stationary Gaussian series. -/
@[blueprint "stationary_gaussian_series_linear.shift"]
theorem weightedStationaryGaussianSeries_shift
    {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (w : ι → ℚˣ) (roots : ι → R) (hc : (∑ i, (w i : ℚ)) ≠ 0) (z : Rˣ)
    (N : ℤ) (Q : PowerSeries R) :
    (let c := ∑ i, (w i : ℚ)
        let m : ℤ := N
        let x : PowerSeries R := PowerSeries.X
        let zInv : R := ↑(z⁻¹ : Rˣ)
        let logRemainder : PowerSeries ℚ := PowerSeries.mk fun k =>
          if k = 0 then 0 else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))
        let halfPower := PowerSeries.binomialSeries R (-1 / 2 : ℚ)
        let stirling : PowerSeries R → PowerSeries R :=
          fun a => PowerSeries.subst a bernoulliStirlingStationaryExpansion
        let normalFactor : PowerSeries R := ∏ i,
          let aInv := PowerSeries.C (algebraMap ℚ R (↑((w i)⁻¹) : ℚ)) * x
          let y := PowerSeries.C (roots i) * aInv
          let rootPhase := PowerSeries.C (-(roots i) * zInv) * PowerSeries.subst y logRemainder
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
        let exponent := algebraMap ℚ R (1 - (Fintype.card ι : ℚ) / 2 - (m : ℚ)) -
          (∑ i, roots i) * zInv
        let integrand : PowerSeries (Polynomial R) :=
          PowerSeries.subst (PowerSeries.C (Polynomial.C (-zInv)) * phase) exp *
            PowerSeries.rescale (Polynomial.C exponent * u) exp *
            PowerSeries.subst inverseCoordinate (normalFactor * (PowerSeries.X * Q))
        let result : PowerSeries R := PowerSeries.mk fun k =>
          let p := PowerSeries.coeff k integrand
          let moments := formalGaussianStationaryMoments p.toPowerSeries
          ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
            PowerSeries.coeff n moments * (z : R) ^ n
        HahnSeries.single (2 * m) (algebraMap ℚ R (c ^ m)) *
          HahnSeries.ofPowerSeries ℤ R result) =
      (let c := ∑ i, (w i : ℚ)
        let m : ℤ := N + 1
        let x : PowerSeries R := PowerSeries.X
        let zInv : R := ↑(z⁻¹ : Rˣ)
        let logRemainder : PowerSeries ℚ := PowerSeries.mk fun k =>
          if k = 0 then 0 else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))
        let halfPower := PowerSeries.binomialSeries R (-1 / 2 : ℚ)
        let stirling : PowerSeries R → PowerSeries R :=
          fun a => PowerSeries.subst a bernoulliStirlingStationaryExpansion
        let normalFactor : PowerSeries R := ∏ i,
          let aInv := PowerSeries.C (algebraMap ℚ R (↑((w i)⁻¹) : ℚ)) * x
          let y := PowerSeries.C (roots i) * aInv
          let rootPhase := PowerSeries.C (-(roots i) * zInv) * PowerSeries.subst y logRemainder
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
        let exponent := algebraMap ℚ R (1 - (Fintype.card ι : ℚ) / 2 - (m : ℚ)) -
          (∑ i, roots i) * zInv
        let integrand : PowerSeries (Polynomial R) :=
          PowerSeries.subst (PowerSeries.C (Polynomial.C (-zInv)) * phase) exp *
            PowerSeries.rescale (Polynomial.C exponent * u) exp *
            PowerSeries.subst inverseCoordinate (normalFactor * (Q))
        let result : PowerSeries R := PowerSeries.mk fun k =>
          let p := PowerSeries.coeff k integrand
          let moments := formalGaussianStationaryMoments p.toPowerSeries
          ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
            PowerSeries.coeff n moments * (z : R) ^ n
        HahnSeries.single (2 * m) (algebraMap ℚ R (c ^ m)) *
          HahnSeries.ofPowerSeries ℤ R result) := by
  have hS : PowerSeries.HasSubst (PowerSeries.C (Polynomial.C (algebraMap ℚ R (∑ i, (w i : ℚ)))) * PowerSeries.X ^ 2 *
        PowerSeries.rescale (-(Polynomial.X : Polynomial R)) (PowerSeries.exp (Polynomial R))) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [map_mul, map_mul, map_pow]
      erw [PowerSeries.constantCoeff_X]
      rw [zero_pow two_ne_zero, mul_zero, zero_mul])
  have ha : algebraMap ℚ R (1 - (Fintype.card ι : ℚ) / 2 - ((N + 1 : ℤ) : ℚ)) =
      algebraMap ℚ R (1 - (Fintype.card ι : ℚ) / 2 - (N : ℚ)) - 1 := by
    rw [← map_one (algebraMap ℚ R), ← map_sub]
    congr 1
    push_cast
    ring
  have hr : PowerSeries.rescale (Polynomial.C (algebraMap ℚ R (1 - (Fintype.card ι : ℚ) / 2 - (N : ℚ)) -
          (∑ i, roots i) * ↑z⁻¹) * Polynomial.X) (PowerSeries.exp (Polynomial R)) * PowerSeries.rescale (-(Polynomial.X : Polynomial R))
        (PowerSeries.exp (Polynomial R)) =
      PowerSeries.rescale (Polynomial.C (algebraMap ℚ R (1 - (Fintype.card ι : ℚ) / 2 - ((N + 1 : ℤ) : ℚ)) -
          (∑ i, roots i) * ↑z⁻¹) * Polynomial.X) (PowerSeries.exp (Polynomial R)) := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, ha]
    congr 1
    simp only [map_sub, Polynomial.C_1]
    ring
  have key : ∀ (E1 : PowerSeries (Polynomial R)) (B : PowerSeries R),
      E1 * PowerSeries.rescale (Polynomial.C (algebraMap ℚ R (1 - (Fintype.card ι : ℚ) / 2 - (N : ℚ)) -
          (∑ i, roots i) * ↑z⁻¹) * Polynomial.X) (PowerSeries.exp (Polynomial R)) *
        PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ R (∑ i, (w i : ℚ)))) * PowerSeries.X ^ 2 *
        PowerSeries.rescale (-(Polynomial.X : Polynomial R)) (PowerSeries.exp (Polynomial R))) (B * (PowerSeries.X * Q)) =
      PowerSeries.C (Polynomial.C (algebraMap ℚ R (∑ i, (w i : ℚ)))) * PowerSeries.X ^ 2 *
        (E1 * PowerSeries.rescale (Polynomial.C (algebraMap ℚ R (1 - (Fintype.card ι : ℚ) / 2 - ((N + 1 : ℤ) : ℚ)) -
          (∑ i, roots i) * ↑z⁻¹) * Polynomial.X) (PowerSeries.exp (Polynomial R)) *
          PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ R (∑ i, (w i : ℚ)))) * PowerSeries.X ^ 2 *
        PowerSeries.rescale (-(Polynomial.X : Polynomial R)) (PowerSeries.exp (Polynomial R))) (B * Q)) := by
    intro E1 B
    rw [mul_left_comm B, PowerSeries.subst_mul hS, PowerSeries.subst_X hS, ← hr]
    ring
  have hF0 : ∑ n ∈ Finset.range ((0 : Polynomial R).natDegree / 2 + 1),
      PowerSeries.coeff n (formalGaussianStationaryMoments (0 : Polynomial R).toPowerSeries) *
        (z : R) ^ n = 0 := by
    simp [formalGaussianStationaryMoments_coeff]
  have hmk : ∀ J : PowerSeries (Polynomial R),
      (PowerSeries.mk fun k =>
        ∑ n ∈ Finset.range ((PowerSeries.coeff k (PowerSeries.C (Polynomial.C (algebraMap ℚ R (∑ i, (w i : ℚ)))) * PowerSeries.X ^ 2 * J)).natDegree / 2 + 1),
          PowerSeries.coeff n (formalGaussianStationaryMoments (PowerSeries.coeff k (PowerSeries.C (Polynomial.C (algebraMap ℚ R (∑ i, (w i : ℚ)))) * PowerSeries.X ^ 2 * J)).toPowerSeries) *
            (z : R) ^ n) =
      PowerSeries.C (algebraMap ℚ R (∑ i, (w i : ℚ))) * PowerSeries.X ^ 2 *
        PowerSeries.mk fun k => ∑ n ∈ Finset.range ((PowerSeries.coeff k J).natDegree / 2 + 1),
          PowerSeries.coeff n (formalGaussianStationaryMoments (PowerSeries.coeff k J).toPowerSeries) *
            (z : R) ^ n := by
    intro J
    ext k
    rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hk
    · rw [PowerSeries.coeff_mk]
      exact formalGaussianStationaryMoments_sum_smul (z : R) _ _
    · rw [mul_zero, mul_zero]
      exact hF0
  dsimp only
  rw [key, hmk, map_mul, map_mul, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X_pow (Γ := ℤ) (R := R) 2]
  rw [← mul_assoc, ← mul_assoc, HahnSeries.C_apply, HahnSeries.single_mul_single,
    HahnSeries.single_mul_single, mul_one, ← map_mul, ← zpow_add_one₀ (by exact_mod_cast hc)]
  rw [show 2 * N + 0 + ((2 : ℕ) : ℤ) = 2 * (N + 1) by push_cast; ring]

end HodgeAtoms
