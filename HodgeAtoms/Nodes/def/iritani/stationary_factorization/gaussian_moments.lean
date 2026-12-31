module

public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.normalization_independence
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import Mathlib.Tactic.Ring

public noncomputable section

open PowerSeries

namespace HodgeAtoms

section

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The phase function `∑_{k ≥ 3} (k - 1) / k! s ^ k = s e ^ s - e ^ s + 1 - s ^ 2 / 2` of the
stationary phase expansion. -/
def stationaryPhase : PowerSeries R :=
  PowerSeries.mk fun k => if k < 3 then 0 else algebraMap ℚ R (((k - 1 : ℕ) : ℚ) / (k.factorial : ℚ))

theorem stationaryPhase_coeff (k : ℕ) : coeff k (stationaryPhase R) =
    if k < 3 then 0 else algebraMap ℚ R (((k - 1 : ℕ) : ℚ) / (k.factorial : ℚ)) := by
  rw [stationaryPhase, coeff_mk]

end

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A power series in the product `s = u t`. -/
private def diag (f : PowerSeries R) : PowerSeries (Polynomial R) :=
  rescale Polynomial.X (PowerSeries.map Polynomial.C f)

private theorem diag_coeff (f : PowerSeries R) (n : ℕ) :
    coeff n (diag f) = Polynomial.monomial n (coeff n f) := by
  rw [diag, coeff_rescale, coeff_map, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]

private theorem diag_mul (f g : PowerSeries R) : diag (f * g) = diag f * diag g := by
  rw [diag, map_mul, map_mul]
  rfl

private theorem diag_pow (f : PowerSeries R) (n : ℕ) : diag (f ^ n) = diag f ^ n := by
  rw [diag, map_pow, map_pow]
  rfl

private theorem diag_exp (a : R) : diag (rescale a (exp R)) =
    rescale (Polynomial.C a * Polynomial.X) (exp (Polynomial R)) := by
  refine PowerSeries.ext fun n => ?_
  rw [diag_coeff, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp, Polynomial.algebraMap_apply,
    mul_pow, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  ring

private def phaseSeries (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries (Polynomial R) :=
  PowerSeries.mk fun k => if k = 0 then 0 else
    Polynomial.monomial (k + 2) (algebraMap ℚ R (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ)))

private theorem X_sq_mul_phaseSeries :
    X ^ 2 * phaseSeries R = diag (stationaryPhase R) := by
  refine PowerSeries.ext fun n => ?_
  rw [diag_coeff, stationaryPhase_coeff, coeff_X_pow_mul']
  by_cases h2 : 2 ≤ n
  · rw [ite_eq_left h2, phaseSeries, coeff_mk]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rw [Nat.add_sub_cancel]
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left (by omega), map_zero]
    · rw [ite_eq_right hk, ite_eq_right (by omega), show k + 2 - 1 = k + 1 by omega]
  · rw [ite_eq_right h2, ite_eq_left (by omega), map_zero]

private theorem coeff_phase_pow_mul (i m : ℕ) (g : PowerSeries R) :
    coeff m (phaseSeries R ^ i * diag g) =
      Polynomial.monomial (m + 2 * i) (coeff (m + 2 * i) (stationaryPhase R ^ i * g)) := by
  have h : X ^ (2 * i) * (phaseSeries R ^ i * diag g) = diag (stationaryPhase R ^ i * g) := by
    rw [diag_mul, diag_pow, ← X_sq_mul_phaseSeries, mul_pow, ← pow_mul, mul_assoc]
  rw [← diag_coeff, ← h, coeff_X_pow_mul]

/-- The moment functional over a fixed range. -/
private def momentSum (L : ℕ) (zz : R) : Polynomial R →ₗ[R] R where
  toFun p := ∑ n ∈ Finset.range L, p.coeff (2 * n) * (Nat.doubleFactorial (2 * n - 1) : R) * zz ^ n
  map_add' p q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.coeff_add]
    ring
  map_smul' c p := by
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.coeff_smul, smul_eq_mul, RingHom.id_apply]
    ring

private theorem momentSum_monomial (L : ℕ) (zz : R) (n : ℕ) (hn : n < L) (a : R) :
    momentSum L zz (Polynomial.monomial (2 * n) a) =
      a * (Nat.doubleFactorial (2 * n - 1) : R) * zz ^ n := by
  show ∑ k ∈ Finset.range L, _ = _
  rw [Finset.sum_eq_single n]
  · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
  · intro k _ hk
    rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega), zero_mul, zero_mul]
  · exact fun h => absurd (Finset.mem_range.mpr hn) h

/-- The coefficients of the integrand of the stationary phase expansion. -/
private theorem coeff_integrand (c q : ℚ) (ρs : R) (z : Rˣ) (NF : PowerSeries R) (M : ℤ)
    (P : PowerSeries R) (D : ℕ) :
    coeff (2 * D) (weightedStationaryIntegrand c q ρs z NF M P) =
      ∑ i ∈ Finset.range (2 * D + 1), ∑ l ∈ Finset.range (D + 1),
        (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * (-(↑(z⁻¹ : Rˣ) : R)) ^ i * algebraMap ℚ R (c ^ l) *
          coeff l (NF * P)) • Polynomial.monomial (2 * (D + i - l))
            (coeff (2 * (D + i - l)) (stationaryPhase R ^ i * rescale
              (algebraMap ℚ R (1 - q / 2 - ((M + l : ℤ) : ℚ)) - ρs * ↑(z⁻¹ : Rˣ)) (exp R))) := by
  obtain ⟨zi, hzi⟩ : ∃ zi : R, zi = ↑(z⁻¹ : Rˣ) := ⟨_, rfl⟩
  have hg0 : constantCoeff (C (Polynomial.C (-zi)) * phaseSeries R) = 0 := by
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (phaseSeries R), phaseSeries, coeff_mk,
      ite_eq_left rfl, mul_zero]
  have hv0 : constantCoeff (C (Polynomial.C (algebraMap ℚ R c)) * X ^ 2 *
      rescale (-Polynomial.X) (exp (Polynomial R))) = 0 := by
    rw [map_mul, map_mul, map_pow, constantCoeff_X, zero_pow two_ne_zero, mul_zero, zero_mul]
  rw [weightedStationaryIntegrand_eq, ← hzi]
  show coeff (2 * D) (subst (C (Polynomial.C (-zi)) * phaseSeries R) (exp (Polynomial R)) * _ * _) = _
  rw [← diag_exp, mul_assoc, mul_comm (subst _ (exp (Polynomial R))),
    coeff_mul_subst_eq_sum_range _ _ hg0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm, coeff_mul_subst_eq_sum_range _ _ hv0, Finset.smul_sum]
  -- the terms beyond `D` vanish
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show D + 1 ≤ 2 * D + 1 by omega))]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hlD : l ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have h1 : diag (rescale (algebraMap ℚ R (1 - q / 2 - (M : ℚ)) - ρs * zi) (exp R)) *
        rescale (-Polynomial.X) (exp (Polynomial R)) ^ l =
        diag (rescale (algebraMap ℚ R (1 - q / 2 - ((M + l : ℤ) : ℚ)) - ρs * zi) (exp R)) := by
      rw [diag_exp, diag_exp, ← map_pow, exp_pow_eq_rescale_exp, rescale_rescale, exp_mul_exp_eq_exp_add]
      congr 2
      push_cast
      simp only [map_sub, map_add, map_natCast, map_intCast]
      ring
    have h2 : diag (rescale (algebraMap ℚ R (1 - q / 2 - (M : ℚ)) - ρs * zi) (exp R)) *
          (C (Polynomial.C (-zi)) * phaseSeries R) ^ i *
          (C (Polynomial.C (algebraMap ℚ R c)) * X ^ 2 *
            rescale (-Polynomial.X) (exp (Polynomial R))) ^ l =
        C (Polynomial.C ((-zi) ^ i * algebraMap ℚ R c ^ l)) * (X ^ (2 * l) *
          (phaseSeries R ^ i * diag (rescale
            (algebraMap ℚ R (1 - q / 2 - ((M + l : ℤ) : ℚ)) - ρs * zi) (exp R)))) := by
      rw [← h1, mul_pow, mul_pow, mul_pow, ← pow_mul]
      simp only [map_mul, map_pow]
      ring
    rw [h2, coeff_C_mul, show 2 * D = 2 * (D - l) + 2 * l by omega, coeff_X_pow_mul,
      coeff_phase_pow_mul, show 2 * (D - l) + 2 * i = 2 * (D + i - l) by omega, coeff_exp,
      Polynomial.algebraMap_apply, one_div, map_pow (algebraMap ℚ R)]
    simp only [smul_eq_mul, Polynomial.smul_eq_C_mul, map_mul, map_pow]
    ring
  · intro l _ hl
    have hlD : D < l := by
      rw [Finset.mem_range, not_lt] at hl
      omega
    have h2 : diag (rescale (algebraMap ℚ R (1 - q / 2 - (M : ℚ)) - ρs * zi) (exp R)) *
          (C (Polynomial.C (-zi)) * phaseSeries R) ^ i *
          (C (Polynomial.C (algebraMap ℚ R c)) * X ^ 2 *
            rescale (-Polynomial.X) (exp (Polynomial R))) ^ l =
        X ^ (2 * l) * (diag (rescale (algebraMap ℚ R (1 - q / 2 - (M : ℚ)) - ρs * zi) (exp R)) *
          (C (Polynomial.C (-zi)) * phaseSeries R) ^ i *
          (C (Polynomial.C (algebraMap ℚ R c)) *
            rescale (-Polynomial.X) (exp (Polynomial R))) ^ l) := by
      rw [mul_pow, mul_pow (C _ * X ^ 2), mul_pow (C (Polynomial.C (algebraMap ℚ R c))) (X ^ 2),
        ← pow_mul, mul_pow (C (Polynomial.C (algebraMap ℚ R c)))]
      ring
    rw [h2, coeff_X_pow_mul', ite_eq_right (by omega), smul_zero, smul_zero]

/-- The coefficients of the weighted stationary Gaussian series. The input is `x ^ N` times the
power series `P`; the coefficients of its product with the normal factor enter with the Taylor
coefficients of a power of the phase function times an exponential. -/
theorem weightedStationaryGaussianSeries_coeff {ι : Type*} [Fintype ι] (w : ι → ℚˣ) (roots : ι → R)
    (hc : (∑ i, (w i : ℚ)) ≠ 0) (z : Rˣ) (f : LaurentSeries R) (N : ℤ) (P : PowerSeries R)
    (hf : f = HahnSeries.single N 1 * HahnSeries.ofPowerSeries ℤ R P) (D : ℕ) :
    (weightedStationaryGaussianSeries w roots hc z f).coeff (2 * (N + D)) =
      ∑ i ∈ Finset.range (2 * D + 1), ∑ l ∈ Finset.range (D + 1),
        algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * (∑ i, (w i : ℚ)) ^ (N + l) *
            (Nat.doubleFactorial (2 * (D + i - l) - 1) : ℚ)) *
          (-(↑(z⁻¹ : Rˣ) : R)) ^ i * (z : R) ^ (D + i - l) *
          coeff (2 * (D + i - l)) (stationaryPhase R ^ i * rescale
            (algebraMap ℚ R (1 - (Fintype.card ι : ℚ) / 2 - ((N + l : ℤ) : ℚ)) -
              (∑ i, roots i) * ↑(z⁻¹ : Rˣ)) (exp R)) *
          coeff l (weightedStationaryNormalFactor w roots z * P) := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℚ, c = ∑ i, (w i : ℚ) := ⟨_, rfl⟩
  have h0 : weightedStationaryGaussianSeries w roots hc z f =
      HahnSeries.single (2 * N) (algebraMap ℚ R (c ^ N)) *
        HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k =>
          ∑ n ∈ Finset.range ((coeff k (weightedStationaryIntegrand c (Fintype.card ι : ℚ)
              (∑ i, roots i) z (weightedStationaryNormalFactor w roots z) N P)).natDegree / 2 + 1),
            coeff n (formalGaussianStationaryMoments
              ((coeff k (weightedStationaryIntegrand c (Fintype.card ι : ℚ) (∑ i, roots i) z
                (weightedStationaryNormalFactor w roots z) N P) : Polynomial R) :
                PowerSeries R)) * (z : R) ^ n) := by
    rw [hcdef]
    simp only [weightedStationaryIntegrand_eq, weightedStationaryNormalFactor_eq]
    exact weightedStationaryGaussianSeries_normalizationIndependence w roots hc z f N P hf
  rw [h0, ← hcdef, show 2 * (N + (D : ℤ)) = ((2 * D : ℕ) : ℤ) + 2 * N by push_cast; ring,
    HahnSeries.coeff_single_mul_add, HahnSeries.ofPowerSeries_apply_coeff, coeff_mk]
  obtain ⟨p, hp⟩ : ∃ p, p = coeff (2 * D) (weightedStationaryIntegrand c (Fintype.card ι : ℚ)
    (∑ i, roots i) z (weightedStationaryNormalFactor w roots z) N P) := ⟨_, rfl⟩
  obtain ⟨L, hL1, hL2⟩ : ∃ L, p.natDegree / 2 + 1 ≤ L ∧ 3 * D + 1 ≤ L :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  rw [← hp, formalGaussianStationaryMoments_sum_eq (z : R) p L hL1]
  show algebraMap ℚ R (c ^ N) * momentSum L (z : R) p = _
  rw [hp, coeff_integrand, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hi' := Finset.mem_range.mp hi
  have hc0 : c ≠ 0 := hcdef ▸ hc
  rw [map_smul, momentSum_monomial L _ _ (by omega), smul_eq_mul, zpow_add₀ hc0, zpow_natCast,
    ]
  simp only [map_mul, map_pow, map_natCast]
  ring

end HodgeAtoms
