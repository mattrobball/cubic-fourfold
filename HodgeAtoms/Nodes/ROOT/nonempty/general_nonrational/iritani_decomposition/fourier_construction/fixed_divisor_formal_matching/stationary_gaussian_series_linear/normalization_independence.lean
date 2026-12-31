module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
public import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.shift

public section

namespace HodgeAtoms

/-- The weighted stationary Gaussian series may be computed from any factorization of its input as a monomial `x^N` times a power series, not only the one given by the order. -/
@[blueprint "stationary_gaussian_series_linear.normalization_independence"]
theorem weightedStationaryGaussianSeries_normalizationIndependence
    {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (w : ι → ℚˣ) (roots : ι → R) (hc : (∑ i, (w i : ℚ)) ≠ 0) (z : Rˣ)
    (f : LaurentSeries R) (N : ℤ) (P : PowerSeries R)
    (hf : f = HahnSeries.single N 1 * HahnSeries.ofPowerSeries ℤ R P) :
    weightedStationaryGaussianSeries w roots hc z f =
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
          HahnSeries.ofPowerSeries ℤ R result) := by
  have hiter : ∀ (k : ℕ) (M : ℤ) (Q : PowerSeries R),
      (let c := ∑ i, (w i : ℚ)
          let m : ℤ := M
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
              PowerSeries.subst inverseCoordinate (normalFactor * (PowerSeries.X ^ k * Q))
          let result : PowerSeries R := PowerSeries.mk fun k =>
            let p := PowerSeries.coeff k integrand
            let moments := formalGaussianStationaryMoments p.toPowerSeries
            ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
              PowerSeries.coeff n moments * (z : R) ^ n
          HahnSeries.single (2 * m) (algebraMap ℚ R (c ^ m)) *
            HahnSeries.ofPowerSeries ℤ R result) =
      (let c := ∑ i, (w i : ℚ)
          let m : ℤ := M + k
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
    intro k
    induction k with
    | zero =>
      intro M Q
      simp only [pow_zero, one_mul, Nat.cast_zero, add_zero]
    | succ k ih =>
      intro M Q
      rw [show (PowerSeries.X : PowerSeries R) ^ (k + 1) * Q = PowerSeries.X * (PowerSeries.X ^ k * Q) by
          ring, weightedStationaryGaussianSeries_shift w roots hc z, ih,
        show M + ((k + 1 : ℕ) : ℤ) = M + 1 + (k : ℤ) by push_cast; ring]
  have hcmp : ∀ (N1 N2 : ℤ) (P1 P2 : PowerSeries R), N1 ≤ N2 →
      HahnSeries.single N1 1 * HahnSeries.ofPowerSeries ℤ R P1 =
        HahnSeries.single N2 1 * HahnSeries.ofPowerSeries ℤ R P2 →
      (let c := ∑ i, (w i : ℚ)
          let m : ℤ := N1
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
              PowerSeries.subst inverseCoordinate (normalFactor * (P1))
          let result : PowerSeries R := PowerSeries.mk fun k =>
            let p := PowerSeries.coeff k integrand
            let moments := formalGaussianStationaryMoments p.toPowerSeries
            ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
              PowerSeries.coeff n moments * (z : R) ^ n
          HahnSeries.single (2 * m) (algebraMap ℚ R (c ^ m)) *
            HahnSeries.ofPowerSeries ℤ R result) =
      (let c := ∑ i, (w i : ℚ)
          let m : ℤ := N2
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
              PowerSeries.subst inverseCoordinate (normalFactor * (P2))
          let result : PowerSeries R := PowerSeries.mk fun k =>
            let p := PowerSeries.coeff k integrand
            let moments := formalGaussianStationaryMoments p.toPowerSeries
            ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
              PowerSeries.coeff n moments * (z : R) ^ n
          HahnSeries.single (2 * m) (algebraMap ℚ R (c ^ m)) *
            HahnSeries.ofPowerSeries ℤ R result) := by
    intro N1 N2 P1 P2 hle heq
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
    have hP : P1 = PowerSeries.X ^ k * P2 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := R)
      have hs : (HahnSeries.single N2 (1 : R) : LaurentSeries R) =
          HahnSeries.single N1 1 * HahnSeries.single (k : ℤ) 1 := by
        rw [HahnSeries.single_mul_single, one_mul, ← hk, add_sub_cancel]
      rw [hs, mul_assoc, ← HahnSeries.ofPowerSeries_X_pow (Γ := ℤ) (R := R) k, ← map_mul] at heq
      have h := congrArg (fun t => HahnSeries.single (-N1) (1 : R) * t) heq
      simp only [← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul] at h
      rw [← HahnSeries.C_apply, HahnSeries.C_one, one_mul, one_mul] at h
      exact h
    rw [hP, hiter, ← hk, add_sub_cancel]
  have hrep : HahnSeries.single f.order 1 * HahnSeries.ofPowerSeries ℤ R f.powerSeriesPart =
      HahnSeries.single N 1 * HahnSeries.ofPowerSeries ℤ R P := by
    rw [← hf]
    exact LaurentSeries.single_order_mul_powerSeriesPart f
  rw [weightedStationaryGaussianSeries_eq]
  rcases le_total f.order N with h | h
  · exact hcmp _ _ _ _ h hrep
  · exact (hcmp _ _ _ _ h hrep.symm).symm

end HodgeAtoms
