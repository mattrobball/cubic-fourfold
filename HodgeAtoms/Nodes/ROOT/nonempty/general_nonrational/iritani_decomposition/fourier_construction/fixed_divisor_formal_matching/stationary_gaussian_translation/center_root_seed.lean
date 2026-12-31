module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient
import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.additive
import HodgeAtoms.Nodes.«def».iritani_center_formal_gaussian_prescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.center_unit_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.independence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- The constants in the unit shift of the ramified Gaussian cancel. -/
private theorem ramified_shift_constant (r j : ℕ) (hr : 2 ≤ r) (m : ℤ) :
    ((1 - (r : ℂ)) * lambdaPhase r j) ^ (-(m + ((r : ℤ) - 1))) * (-1) ^ r =
      ((1 - (r : ℂ)) * lambdaPhase r j) ^ (-m) * (1 - (r : ℂ)) ^ (1 - (r : ℤ)) := by
  have ha : (1 - (r : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 1 ≠ r by omega))
  have hpow := lambdaPhase_pow r j hr
  have hL : lambdaPhase r j ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hpow
    exact pow_ne_zero r (neg_ne_zero.mpr one_ne_zero) hpow.symm
  have hz : lambdaPhase r j ^ (1 - (r : ℤ)) * (-1) ^ r = 1 := by
    rw [← hpow, ← zpow_natCast, ← zpow_add₀ hL, Nat.cast_sub (by omega), Nat.cast_one,
      show 1 - (r : ℤ) + ((r : ℤ) - 1) = 0 by ring, zpow_zero]
  rw [show -(m + ((r : ℤ) - 1)) = -m + (1 - (r : ℤ)) by ring, zpow_add₀ (mul_ne_zero ha hL),
    mul_zpow (1 - (r : ℂ)) (lambdaPhase r j) (1 - (r : ℤ))]
  linear_combination (((1 - (r : ℂ)) * lambdaPhase r j) ^ (-m) * (1 - (r : ℂ)) ^ (1 - (r : ℤ))) * hz

/-- If `μ` is the series `λ / ∏ (ρ_i + z - λ)` in `1 / λ`, then the ramified centre Gaussian of `μ`
is the ramified centre Gaussian of `1`, moved by `r - 1`. -/
@[blueprint "ramified_gaussian_unit_shift_one"]
theorem ramifiedGaussian_unitShift_one {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra ℚ R]
    [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ) (roots : Fin r → R)
    (μ : LaurentSeries R)
    (hμ : (∏ i, (1 - HahnSeries.C (roots i + (z : R)) * HahnSeries.single 1 1)) * μ =
      HahnSeries.single ((r : ℤ) - 1) ((-1) ^ r)) (m : ℤ) :
    (iritaniCenterRamifiedGaussianCoefficient r hr j z roots μ).coeff (m + ((r : ℤ) - 1)) =
      (iritaniCenterRamifiedGaussianCoefficient r hr j z roots 1).coeff m := by
  have hc : (∑ i : Option (Fin r),
      (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ≠ 0 := by
    have h : (∑ i : Option (Fin r),
        (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) = 1 - (r : ℚ) := by
      simp [Fintype.sum_option, sub_eq_add_neg]
    rw [h]
    exact sub_ne_zero.mpr (by exact_mod_cast (show 1 ≠ r by omega))
  have h2 := weightedStationaryGaussianSeries_centerUnitShift r hr z roots μ (2 * m)
  have hin : HahnSeries.single (1 - (r : ℤ)) (1 : R) *
      (∏ i, (1 - HahnSeries.C (roots i + (z : R)) * HahnSeries.single 1 1)) * μ =
        HahnSeries.C ((-1) ^ r) * 1 := by
    rw [mul_assoc, hμ, HahnSeries.single_mul_single, one_mul, mul_one, HahnSeries.C_apply,
      show 1 - (r : ℤ) + ((r : ℤ) - 1) = 0 by ring]
  have h1 := weightedStationaryGaussianSeries_translation
    (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
    (fun i : Option (Fin r) => i.elim 0 roots) hc z (-(z : R))
  have hroots : (fun i : Option (Fin r) => i.elim 0 roots +
      algebraMap ℚ R (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ) * -(z : R)) =
        fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => roots i + (z : R)) := by
    funext i
    cases i <;> simp
  rw [hroots] at h1
  rw [hin, weightedStationaryGaussianSeries_const_mul, h1, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul] at h2
  rw [iritaniCenterRamifiedGaussianCoefficient_coeff, iritaniCenterRamifiedGaussianCoefficient_coeff,
    iritaniCenterFormalGaussianPrescription_eq r hr z roots 1 _ hc,
    iritaniCenterFormalGaussianPrescription_eq r hr z roots 1 _ hc, one_mul, one_mul,
    show 2 * (m + ((r : ℤ) - 1)) = 2 * m + 2 * ((r : ℤ) - 1) by ring]
  have hk := congrArg (algebraMap ℂ R) (ramified_shift_constant r j hr m)
  rw [map_mul, map_mul, map_pow, map_neg, map_one] at hk
  have hq : algebraMap ℚ R ((1 - (r : ℚ)) ^ (1 - (r : ℤ))) =
      algebraMap ℂ R ((1 - (r : ℂ)) ^ (1 - (r : ℤ))) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ R, eq_ratCast]
    push_cast
    rfl
  rw [hq] at h2
  have hsq : ((-1 : R) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
  linear_combination (-(algebraMap ℂ R (((1 - (r : ℂ)) * lambdaPhase r j) ^
      (-(m + ((r : ℤ) - 1)))) * (weightedStationaryGaussianSeries
        (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim 0 roots) hc z μ).coeff (2 * m + 2 * ((r : ℤ) - 1)))) * hsq +
    ((-1 : R) ^ r * (weightedStationaryGaussianSeries
        (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim 0 roots) hc z μ).coeff (2 * m + 2 * ((r : ℤ) - 1))) * hk -
    ((-1 : R) ^ r * algebraMap ℂ R (((1 - (r : ℂ)) * lambdaPhase r j) ^ (-m))) * h2 +
    (algebraMap ℂ R (((1 - (r : ℂ)) * lambdaPhase r j) ^ (-m)) * (weightedStationaryGaussianSeries
        (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim 0 roots) hc z 1).coeff (2 * m)) * hsq

end HodgeAtoms
