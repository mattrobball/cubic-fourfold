module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import TauCeti.RingTheory.LaurentSeries.Ramified
import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.normalization_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_root_mul.moment_identity
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- Truncated Gaussian moment sum of a polynomial (local notation only). -/
local notation "msum " z:max p:max =>
  ∑ n ∈ Finset.range (Polynomial.natDegree p / 2 + 1),
    PowerSeries.coeff n (formalGaussianStationaryMoments ((p : Polynomial _) : PowerSeries _)) *
      z ^ n

/-- Coefficient of a Hahn monomial times a power series, at an integer index. -/
theorem coeff_single_mul_ofPowerSeries {R : Type*} [CommRing R] (M : ℤ) (a : R)
    (S : PowerSeries R) (i : ℤ) :
    (HahnSeries.single M a * HahnSeries.ofPowerSeries ℤ R S).coeff i =
      if i - M < 0 then 0 else a * PowerSeries.coeff (i - M).natAbs S := by
  conv_lhs => rw [show i = (i - M) + M by ring]
  rw [HahnSeries.coeff_single_mul_add]
  have := PowerSeries.coeff_coe (R := R) S (i - M)
  erw [this]
  split_ifs <;> simp

/-- Multiplying the input of the one-root stationary Gaussian series by `λ` (the inverse of the
Laurent variable) acts on the even part, after scaling by `w`, as `S + (z S ∂_S + ρ)` up to
sign: the coefficient at `n` becomes the coefficient at `n + 1` minus `z n + ρ` times the
coefficient at `n`. -/
@[blueprint "stationary_gaussian_series_root_mul.inverse_variable_mul"]
theorem stationaryGaussianSeries_rootMul_inverseVariableMul {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) (f : LaurentSeries R) (n : ℤ) :
    algebraMap ℚ R (w : ℚ) *
      (LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
        (fun _ => ρ) (by simp) z (HahnSeries.single (-1) 1 * f)) 0).coeff n =
      (LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
        (fun _ => ρ) (by simp) z (f)) 0).coeff (n + 1) -
      ((z : R) * (n : R) + ρ) * (LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
        (fun _ => ρ) (by simp) z (f)) 0).coeff n := by
  classical
  set N := f.order with hN
  set P := f.powerSeriesPart with hP
  have hf : f = HahnSeries.single N 1 * HahnSeries.ofPowerSeries ℤ R P :=
    (LaurentSeries.single_order_mul_powerSeriesPart f).symm
  have hl : HahnSeries.single (-1) 1 * f =
      HahnSeries.single (N - 1) 1 * HahnSeries.ofPowerSeries ℤ R P := by
    rw [hf, ← mul_assoc, HahnSeries.single_mul_single, one_mul, neg_add_eq_sub]
  let K : ℤ → ℕ → R := fun M k => msum (z : R)
    (PowerSeries.coeff k (weightedStationaryIntegrand (w : ℚ) 1 ρ z (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) M P))
  have hc : (∑ i : Unit, (((fun _ : Unit => w) i : ℚˣ) : ℚ)) = (w : ℚ) := by simp
  have hq : ((Fintype.card Unit : ℕ) : ℚ) = 1 := by simp
  have hs : (∑ i : Unit, (fun _ : Unit => ρ) i) = ρ := by simp
  have hW : ∀ (g : LaurentSeries R) (M : ℤ),
      g = HahnSeries.single M 1 * HahnSeries.ofPowerSeries ℤ R P →
      weightedStationaryGaussianSeries (fun _ : Unit => w) (fun _ => ρ) (by simp) z g =
        HahnSeries.single (2 * M) (algebraMap ℚ R ((w : ℚ) ^ M)) *
          HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k => K M k) := by
    intro g M hg
    have h0 : weightedStationaryGaussianSeries (fun _ : Unit => w) (fun _ => ρ) (by simp) z g =
        HahnSeries.single (2 * M) (algebraMap ℚ R
            ((∑ i : Unit, (((fun _ : Unit => w) i : ℚˣ) : ℚ)) ^ M)) *
          HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k => msum (z : R)
            (PowerSeries.coeff k (weightedStationaryIntegrand (∑ i : Unit, (((fun _ : Unit => w) i : ℚˣ) : ℚ))
              ((Fintype.card Unit : ℕ) : ℚ) (∑ i : Unit, (fun _ : Unit => ρ) i) z (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) M P))) := by
      simp only [weightedStationaryIntegrand_eq, weightedStationaryNormalFactor_eq]
      exact weightedStationaryGaussianSeries_normalizationIndependence (fun _ : Unit => w)
        (fun _ => ρ) (by simp) z g M P hg
    rw [h0, hc, hq, hs]
  -- the moment recursion
  have hm : ∀ k, msum (z : R) (PowerSeries.coeff k
      ((PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) - 1) *
          weightedStationaryIntegrand (w : ℚ) 1 ρ z (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) N P +
        PowerSeries.X ^ 2 *
          (PowerSeries.C (Polynomial.C (algebraMap ℚ R (1 / 2) * (z : R))) *
              (PowerSeries.X * PowerSeries.derivative (R := Polynomial R)
                (weightedStationaryIntegrand (w : ℚ) 1 ρ z (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) N P)) +
            PowerSeries.C (Polynomial.C ((z : R) * (N : R) + ρ)) *
              weightedStationaryIntegrand (w : ℚ) 1 ρ z (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) N P))) = 0 := by
    simp only [weightedStationaryIntegrand_eq, weightedStationaryNormalFactor_eq]
    exact stationaryGaussianSeries_rootMul_momentIdentity w ρ z N P
  have hX : ∀ k, PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative (R := Polynomial R)
      (weightedStationaryIntegrand (w : ℚ) 1 ρ z (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) N P)) =
        Polynomial.C (k : R) * PowerSeries.coeff k (weightedStationaryIntegrand (w : ℚ) 1 ρ z (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) N P) := by
    intro k
    rcases k with _ | k
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp [mul_comm]
  have hlin : ∀ k, PowerSeries.coeff k
      ((PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) - 1) *
          weightedStationaryIntegrand (w : ℚ) 1 ρ z (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) N P) =
        PowerSeries.coeff k (weightedStationaryIntegrand (w : ℚ) 1 ρ z (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) (N - 1) P) -
          PowerSeries.coeff k (weightedStationaryIntegrand (w : ℚ) 1 ρ z (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) N P) := by
    intro k
    rw [sub_mul, one_mul, weightedStationaryIntegrand_shift, map_sub]
  have hrec0 : K (N - 1) 0 = K N 0 := by
    have h := hm 0
    rw [map_add, hlin, PowerSeries.coeff_X_pow_mul'] at h
    simp only [show ¬ (2 ≤ 0) by omega, ite_false, add_zero, formalGaussianStationaryMoments_sum_sub] at h
    exact sub_eq_zero.mp h
  have hrec : ∀ k, K (N - 1) (k + 2) =
      K N (k + 2) - (algebraMap ℚ R (1 / 2) * (z : R) * (k : R) + ((z : R) * (N : R) + ρ)) *
        K N k := by
    intro k
    have h := hm (k + 2)
    rw [map_add, hlin, PowerSeries.coeff_X_pow_mul', if_pos (by omega),
      show k + 2 - 2 = k by omega, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      hX, ← mul_assoc, ← map_mul, ← add_mul, ← map_add, formalGaussianStationaryMoments_sum_add, formalGaussianStationaryMoments_sum_sub, formalGaussianStationaryMoments_sum_smul] at h
    simp only [K]
    linear_combination h
  -- coefficient bookkeeping
  rw [hW _ (N - 1) hl, hW f N hf]
  simp only [LaurentSeries.coeff_contract, coeff_single_mul_ofPowerSeries, PNat.val_ofNat,
    Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero, add_zero]
  have hw : algebraMap ℚ R ((w : ℚ) ^ N) =
      algebraMap ℚ R (w : ℚ) * algebraMap ℚ R ((w : ℚ) ^ (N - 1)) := by
    rw [← map_mul, ← zpow_one_add₀ (Units.ne_zero w)]
    congr 2
    ring
  have h12 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  rcases le_or_gt N n with h | h
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    obtain rfl : n = N + j := by omega
    rw [show 2 * (N + j) - 2 * (N - 1) = ((2 * j + 2 : ℕ) : ℤ) by push_cast; ring,
      show 2 * (N + j + 1) - 2 * N = ((2 * j + 2 : ℕ) : ℤ) by push_cast; ring,
      show 2 * (N + j) - 2 * N = ((2 * j : ℕ) : ℤ) by push_cast; ring,
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [Int.natAbs_cast, PowerSeries.coeff_mk]
    rw [hrec (2 * j), hw]
    push_cast
    linear_combination (-(algebraMap ℚ R (w : ℚ) * algebraMap ℚ R ((w : ℚ) ^ (N - 1))) *
      K N (2 * j) * (z : R) * (j : R)) * h12
  · rcases (show n = N - 1 ∨ n < N - 1 by omega) with h' | h'
    · subst h'
      rw [show 2 * (N - 1) - 2 * (N - 1) = ((0 : ℕ) : ℤ) by simp,
        show 2 * (N - 1 + 1) - 2 * N = ((0 : ℕ) : ℤ) by push_cast; ring,
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [Int.natAbs_cast, PowerSeries.coeff_mk, mul_zero, sub_zero]
      rw [hrec0, hw]
      ring
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      ring

end HodgeAtoms
