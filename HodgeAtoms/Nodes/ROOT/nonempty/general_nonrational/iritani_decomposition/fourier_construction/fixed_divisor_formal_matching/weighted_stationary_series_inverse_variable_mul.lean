module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.normalization_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_root_mul.inverse_variable_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.weighted_stationary_series_inverse_variable_mul.integrand_identity
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- Truncated Gaussian moment sum of a polynomial (local notation only). -/
local notation "msum " z:max p:max =>
  ∑ n ∈ Finset.range (Polynomial.natDegree p / 2 + 1),
    PowerSeries.coeff n (formalGaussianStationaryMoments ((p : Polynomial _) : PowerSeries _)) *
      z ^ n

/-- Multiplying the input of the stationary Gaussian series of a finite family of roots by `λ`
(the inverse of the Laurent variable). With `c` the sum of the weights, `q` the number of roots
and `ρ` their sum, the coefficient at `i`, scaled by `c`, becomes the coefficient at `i + 2`
minus `(z / 2) (i + q - 1) + ρ` times the coefficient at `i`. -/
@[blueprint "weighted_stationary_series_inverse_variable_mul"]
theorem weightedStationaryGaussianSeries_inverseVariableMul {R ι : Type*} [CommRing R]
    [Algebra ℚ R] [Fintype ι] (w : ι → ℚˣ) (roots : ι → R) (hc : (∑ j, (w j : ℚ)) ≠ 0)
    (z : Rˣ) (f : LaurentSeries R) (i : ℤ) :
    algebraMap ℚ R (∑ j, (w j : ℚ)) *
      (weightedStationaryGaussianSeries w roots hc z (HahnSeries.single (-1) 1 * f)).coeff i =
      (weightedStationaryGaussianSeries w roots hc z f).coeff (i + 2) -
        (algebraMap ℚ R (((i : ℚ) + Fintype.card ι - 1) / 2) * (z : R) + ∑ j, roots j) *
          (weightedStationaryGaussianSeries w roots hc z f).coeff i := by
  classical
  set N := f.order
  set P := f.powerSeriesPart
  set c : ℚ := ∑ j, (w j : ℚ) with hcdef
  set ρ : R := ∑ j, roots j with hρ
  set q : ℚ := (Fintype.card ι : ℚ) with hq
  set NF := weightedStationaryNormalFactor w roots z with hNF
  have hf : f = HahnSeries.single N 1 * HahnSeries.ofPowerSeries ℤ R P :=
    (LaurentSeries.single_order_mul_powerSeriesPart f).symm
  have hl : HahnSeries.single (-1) 1 * f =
      HahnSeries.single (N - 1) 1 * HahnSeries.ofPowerSeries ℤ R P := by
    rw [hf, ← mul_assoc, HahnSeries.single_mul_single, one_mul, neg_add_eq_sub]
  let J : ℤ → PowerSeries (Polynomial R) := fun M => weightedStationaryIntegrand c q ρ z NF M P
  let K : ℤ → ℕ → R := fun M k => msum (z : R) (PowerSeries.coeff k (J M))
  have hW : ∀ (g : LaurentSeries R) (M : ℤ),
      g = HahnSeries.single M 1 * HahnSeries.ofPowerSeries ℤ R P →
      weightedStationaryGaussianSeries w roots hc z g =
        HahnSeries.single (2 * M) (algebraMap ℚ R (c ^ M)) *
          HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k => K M k) := by
    intro g M hg
    simp only [K, J, hNF, weightedStationaryIntegrand_eq, weightedStationaryNormalFactor_eq]
    exact weightedStationaryGaussianSeries_normalizationIndependence w roots hc z g M P hg
  have hX : ∀ k, PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative (R := Polynomial R)
      (J N)) = Polynomial.C (k : R) * PowerSeries.coeff k (J N) := by
    intro k
    rcases k with _ | k
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp [mul_comm]
  have hlin : ∀ k, PowerSeries.coeff k
      ((PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) - 1) * J N) =
        PowerSeries.coeff k (J (N - 1)) - PowerSeries.coeff k (J N) := by
    intro k
    rw [sub_mul, one_mul, weightedStationaryIntegrand_shift, map_sub]
  have hrec : ∀ k : ℕ, K (N - 1) k = K N k -
      if 2 ≤ k then (algebraMap ℚ R (1 / 2) * (z : R) * ((k - 2 : ℕ) : R) +
        ((z : R) * algebraMap ℚ R ((N : ℚ) + (q - 1) / 2) + ρ)) * K N (k - 2) else 0 := by
    intro k
    have h := weightedStationaryIntegrand_momentIdentity c q ρ z NF N P k
    dsimp only at h
    rw [show weightedStationaryIntegrand c q ρ z NF N P = J N from rfl] at h
    rw [map_add, hlin, PowerSeries.coeff_X_pow_mul'] at h
    split_ifs at h ⊢ with hk
    · rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        hX, ← mul_assoc, ← map_mul, ← add_mul, ← map_add, formalGaussianStationaryMoments_sum_add,
        formalGaussianStationaryMoments_sum_sub, formalGaussianStationaryMoments_sum_smul] at h
      simp only [K]
      linear_combination h
    · rw [add_zero, formalGaussianStationaryMoments_sum_sub] at h
      simp only [K]
      linear_combination h
  -- coefficient bookkeeping
  rw [hW _ (N - 1) hl, hW f N hf]
  simp only [coeff_single_mul_ofPowerSeries]
  have hw : algebraMap ℚ R (c ^ N) =
      algebraMap ℚ R c * algebraMap ℚ R (c ^ (N - 1)) := by
    rw [← map_mul, ← zpow_one_add₀ hc]
    congr 2
    ring
  rcases le_or_gt (2 * (N - 1)) i with h | h
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    obtain rfl : i = 2 * (N - 1) + j := by omega
    rw [show 2 * (N - 1) + (j : ℤ) - 2 * (N - 1) = (j : ℤ) by ring,
      show 2 * (N - 1) + (j : ℤ) + 2 - 2 * N = (j : ℤ) by ring,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Int.natAbs_natCast, PowerSeries.coeff_mk]
    rw [hrec j, hw]
    by_cases hj2 : 2 ≤ j
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj2
      rw [ite_eq_left hj2, ite_eq_right (by push_cast; omega),
        show (2 * (N - 1) + ((2 + k : ℕ) : ℤ) - 2 * N).natAbs = k by push_cast; omega,
        show 2 + k - 2 = k by omega]
      have hcoef : algebraMap ℚ R ((((2 * (N - 1) + ((2 + k : ℕ) : ℤ) : ℤ) : ℚ) + q - 1) / 2) =
          algebraMap ℚ R (1 / 2) * (k : R) + algebraMap ℚ R ((N : ℚ) + (q - 1) / 2) := by
        rw [← map_natCast (algebraMap ℚ R) k, ← map_mul, ← map_add]
        congr 1
        push_cast
        ring
      rw [hcoef]
      ring
    · rw [ite_eq_right hj2, ite_eq_left (by omega)]
      ring
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    ring

end HodgeAtoms
