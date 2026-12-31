module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
public import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api

public section

namespace HodgeAtoms

/-- For a fixed normalization exponent, the defining expression of the weighted stationary Gaussian series is linear in the power-series part. -/
@[blueprint "stationary_gaussian_series_linear.formula_linear"]
theorem weightedStationaryGaussianSeries_formulaLinear
    {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (w : ι → ℚˣ) (roots : ι → R) (hc : (∑ i, (w i : ℚ)) ≠ 0) (z : Rˣ)
    (N : ℤ) (b : R) (P Q : PowerSeries R) :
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
            PowerSeries.subst inverseCoordinate (normalFactor * (P + Q))
        let result : PowerSeries R := PowerSeries.mk fun k =>
          let p := PowerSeries.coeff k integrand
          let moments := formalGaussianStationaryMoments p.toPowerSeries
          ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
            PowerSeries.coeff n moments * (z : R) ^ n
        HahnSeries.single (2 * m) (algebraMap ℚ R (c ^ m)) *
          HahnSeries.ofPowerSeries ℤ R result) =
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
            PowerSeries.subst inverseCoordinate (normalFactor * (P))
        let result : PowerSeries R := PowerSeries.mk fun k =>
          let p := PowerSeries.coeff k integrand
          let moments := formalGaussianStationaryMoments p.toPowerSeries
          ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
            PowerSeries.coeff n moments * (z : R) ^ n
        HahnSeries.single (2 * m) (algebraMap ℚ R (c ^ m)) *
          HahnSeries.ofPowerSeries ℤ R result) +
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
            PowerSeries.subst inverseCoordinate (normalFactor * (Q))
        let result : PowerSeries R := PowerSeries.mk fun k =>
          let p := PowerSeries.coeff k integrand
          let moments := formalGaussianStationaryMoments p.toPowerSeries
          ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
            PowerSeries.coeff n moments * (z : R) ^ n
        HahnSeries.single (2 * m) (algebraMap ℚ R (c ^ m)) *
          HahnSeries.ofPowerSeries ℤ R result) ∧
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
            PowerSeries.subst inverseCoordinate (normalFactor * (PowerSeries.C b * P))
        let result : PowerSeries R := PowerSeries.mk fun k =>
          let p := PowerSeries.coeff k integrand
          let moments := formalGaussianStationaryMoments p.toPowerSeries
          ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
            PowerSeries.coeff n moments * (z : R) ^ n
        HahnSeries.single (2 * m) (algebraMap ℚ R (c ^ m)) *
          HahnSeries.ofPowerSeries ℤ R result) =
      HahnSeries.C b * (let c := ∑ i, (w i : ℚ)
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
            PowerSeries.subst inverseCoordinate (normalFactor * (P))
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
      rw [zero_pow two_ne_zero, mul_zero,
        zero_mul])
  dsimp only
  constructor
  · rw [← mul_add, ← map_add]
    refine congrArg (fun t => HahnSeries.single _ _ * HahnSeries.ofPowerSeries ℤ R t) ?_
    ext k
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_add,
      PowerSeries.subst_add hS, mul_add, map_add, formalGaussianStationaryMoments_sum_add]
  · have key : ∀ (k : ℕ) (A : PowerSeries (Polynomial R)) (B : PowerSeries R),
        PowerSeries.coeff k (A * PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ R (∑ i, (w i : ℚ)))) * PowerSeries.X ^ 2 *
        PowerSeries.rescale (-(Polynomial.X : Polynomial R)) (PowerSeries.exp (Polynomial R)))
          (B * (PowerSeries.C b * P))) =
        Polynomial.C b * PowerSeries.coeff k (A * PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ R (∑ i, (w i : ℚ)))) * PowerSeries.X ^ 2 *
        PowerSeries.rescale (-(Polynomial.X : Polynomial R)) (PowerSeries.exp (Polynomial R))) (B * P)) := by
      intro k A B
      rw [mul_left_comm B, ← PowerSeries.smul_eq_C_mul (B * P) b, PowerSeries.subst_smul hS, mul_smul_comm,
        PowerSeries.coeff_smul, Polynomial.smul_eq_C_mul]
    rw [mul_left_comm (HahnSeries.C b), ← HahnSeries.ofPowerSeries_C, ← map_mul]
    refine congrArg (fun t => HahnSeries.single _ _ * HahnSeries.ofPowerSeries ℤ R t) ?_
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, key, formalGaussianStationaryMoments_sum_smul]

end HodgeAtoms
