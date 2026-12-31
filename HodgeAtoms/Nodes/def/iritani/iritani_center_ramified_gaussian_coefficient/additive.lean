module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.api
import HodgeAtoms.Nodes.«def».iritani_center_formal_gaussian_prescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.normalization_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.formula_linear
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- A Laurent series whose coefficients vanish below `n` is `X ^ n` times a power series. -/
private theorem laurentSeries_eq_single_mul {R : Type*} [CommRing R] (f : LaurentSeries R) (n : ℤ)
    (h : ∀ k < n, f.coeff k = 0) :
    ∃ P : PowerSeries R, f = HahnSeries.single n 1 * HahnSeries.ofPowerSeries ℤ R P := by
  refine ⟨PowerSeries.mk fun i => f.coeff (n + i), ?_⟩
  ext k
  rw [HahnSeries.coeff_single_mul, one_mul]
  refine Eq.trans ?_ (PowerSeries.coeff_coe (R := R) _ (k - n)).symm
  split_ifs with hk
  · exact h k (by omega)
  · rw [PowerSeries.coeff_mk, show n + ((k - n).natAbs : ℤ) = k by omega]

/-- The coefficients of `X ^ n` times a power series vanish below `n`. -/
private theorem single_mul_coeff_eq_zero {R : Type*} [CommRing R] (n : ℤ) (a : R)
    (P : PowerSeries R) (k : ℤ) (hk : k < n) :
    (HahnSeries.single n a * HahnSeries.ofPowerSeries ℤ R P).coeff k = 0 := by
  rw [HahnSeries.coeff_single_mul]
  refine (congrArg (a * ·) (PowerSeries.coeff_coe (R := R) P (k - n))).trans ?_
  rw [ite_eq_left (by omega), mul_zero]

section Weighted

variable {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι] (w : ι → ℚˣ) (roots : ι → R)
  (hc : (∑ i, (w i : ℚ)) ≠ 0) (z : Rˣ)

/-- The weighted stationary Gaussian series is additive in its input. -/
@[blueprint "weighted_stationary_gaussian_series_add"]
theorem weightedStationaryGaussianSeries_add (f g : LaurentSeries R) :
    weightedStationaryGaussianSeries w roots hc z (f + g) =
      weightedStationaryGaussianSeries w roots hc z f +
        weightedStationaryGaussianSeries w roots hc z g := by
  obtain ⟨Pf, hf⟩ := laurentSeries_eq_single_mul f (min f.order g.order) fun k hk =>
    HahnSeries.coeff_eq_zero_of_lt_order (hk.trans_le (min_le_left _ _))
  obtain ⟨Pg, hg⟩ := laurentSeries_eq_single_mul g (min f.order g.order) fun k hk =>
    HahnSeries.coeff_eq_zero_of_lt_order (hk.trans_le (min_le_right _ _))
  have hfg : f + g = HahnSeries.single (min f.order g.order) 1 *
      HahnSeries.ofPowerSeries ℤ R (Pf + Pg) := by
    rw [map_add, mul_add, ← hf, ← hg]
  exact (weightedStationaryGaussianSeries_normalizationIndependence w roots hc z (f + g) _ _
    hfg).trans ((weightedStationaryGaussianSeries_formulaLinear w roots hc z _ 0 Pf Pg).1.trans
      (congrArg₂ (· + ·)
        (weightedStationaryGaussianSeries_normalizationIndependence w roots hc z f _ _ hf).symm
        (weightedStationaryGaussianSeries_normalizationIndependence w roots hc z g _ _ hg).symm))

/-- The weighted stationary Gaussian series is linear over the coefficients. -/
@[blueprint "weighted_stationary_gaussian_series_const_mul"]
theorem weightedStationaryGaussianSeries_const_mul (b : R) (f : LaurentSeries R) :
    weightedStationaryGaussianSeries w roots hc z (HahnSeries.C b * f) =
      HahnSeries.C b * weightedStationaryGaussianSeries w roots hc z f := by
  have hf : f = HahnSeries.single f.order 1 * HahnSeries.ofPowerSeries ℤ R f.powerSeriesPart :=
    (LaurentSeries.single_order_mul_powerSeriesPart f).symm
  have hbf : HahnSeries.C b * f = HahnSeries.single f.order 1 *
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.C b * f.powerSeriesPart) := by
    rw [map_mul, HahnSeries.ofPowerSeries_C, mul_left_comm, ← hf]
  exact (weightedStationaryGaussianSeries_normalizationIndependence w roots hc z _ _ _
    hbf).trans ((weightedStationaryGaussianSeries_formulaLinear w roots hc z _ b f.powerSeriesPart
      0).2.trans (congrArg (HahnSeries.C b * ·)
        (weightedStationaryGaussianSeries_normalizationIndependence w roots hc z f _ _ hf).symm))

/-- An input of order at least `n` gives a weighted stationary Gaussian series of order at least
`2 n`. -/
@[blueprint "weighted_stationary_gaussian_series_coeff_eq_zero"]
theorem weightedStationaryGaussianSeries_coeff_eq_zero (f : LaurentSeries R) (n : ℤ)
    (h : ∀ k < n, f.coeff k = 0) (k : ℤ) (hk : k < 2 * n) :
    (weightedStationaryGaussianSeries w roots hc z f).coeff k = 0 := by
  obtain ⟨P, hP⟩ := laurentSeries_eq_single_mul f n h
  refine (congrArg (fun s => s.coeff k)
    (weightedStationaryGaussianSeries_normalizationIndependence w roots hc z f n P hP)).trans ?_
  exact single_mul_coeff_eq_zero (2 * n) _ _ k hk

end Weighted

/-- The ramified centre Gaussian is an additive map, linear over the coefficients, that does not
lower orders. -/
@[blueprint "iritani_center_ramified_gaussian_additive"]
theorem exists_ramifiedGaussian_addMonoidHom {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra ℚ R]
    [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ) (roots : Fin r → R) :
    ∃ E : LaurentSeries R →+ LaurentSeries R,
      (∀ f, E f = iritaniCenterRamifiedGaussianCoefficient r hr j z roots f) ∧
      (∀ (a : R) f m, (E (HahnSeries.single 0 a * f)).coeff m = a * (E f).coeff m) ∧
      ∀ f n, (∀ k < n, f.coeff k = 0) → ∀ k < n, (E f).coeff k = 0 := by
  have hc : (∑ i : Option (Fin r),
      (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ≠ 0 := by
    have hr1 : (r : ℚ) ≠ 1 := by exact_mod_cast (show r ≠ 1 by omega)
    have h : (∑ i : Option (Fin r),
        (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) = 1 - (r : ℚ) := by
      simp [Fintype.sum_option, sub_eq_add_neg]
    rw [h]
    exact sub_ne_zero.mpr hr1.symm
  have hadd (f g : LaurentSeries R) : iritaniCenterRamifiedGaussianCoefficient r hr j z roots
      (f + g) = iritaniCenterRamifiedGaussianCoefficient r hr j z roots f +
        iritaniCenterRamifiedGaussianCoefficient r hr j z roots g := by
    ext m
    simp only [iritaniCenterRamifiedGaussianCoefficient_coeff,
      iritaniCenterFormalGaussianPrescription_eq r hr z roots 1 _ hc, one_mul,
      weightedStationaryGaussianSeries_add, HahnSeries.coeff_add, mul_add]
  refine ⟨AddMonoidHom.mk' (iritaniCenterRamifiedGaussianCoefficient r hr j z roots) hadd,
    fun _ => rfl, fun a f m => ?_, fun f n h k hk => ?_⟩
  · change (iritaniCenterRamifiedGaussianCoefficient r hr j z roots (HahnSeries.C a * f)).coeff m =
      a * (iritaniCenterRamifiedGaussianCoefficient r hr j z roots f).coeff m
    simp only [iritaniCenterRamifiedGaussianCoefficient_coeff,
      iritaniCenterFormalGaussianPrescription_eq r hr z roots 1 _ hc, one_mul]
    rw [weightedStationaryGaussianSeries_const_mul]
    simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    ring
  · change (iritaniCenterRamifiedGaussianCoefficient r hr j z roots f).coeff k = 0
    rw [iritaniCenterRamifiedGaussianCoefficient_coeff,
      iritaniCenterFormalGaussianPrescription_eq r hr z roots 1 _ hc, one_mul,
      weightedStationaryGaussianSeries_coeff_eq_zero _ _ hc z f n h _ (by omega), mul_zero]

end HodgeAtoms
