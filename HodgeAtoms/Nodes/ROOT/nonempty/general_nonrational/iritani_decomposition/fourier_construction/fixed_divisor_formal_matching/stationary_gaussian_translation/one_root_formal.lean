module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.normal_factor_r_derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.normal_factor_s_derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.normal_factor_algebra
import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.log_remainder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- The one-root translation identity at the formal root: for a unit constant
in the root variable, the weight times the root derivative of the one-root
normal factor plus `x^2` times its series derivative is
`-x (rho/z + 1/2)` times the normal factor, where `rho` is the formal root. -/
@[blueprint "stationary_gaussian_translation.one_root_formal"]
theorem stationaryGaussianTranslation_oneRootFormal {R : Type*} [CommRing R]
    [Algebra ℚ R] (w : ℚˣ) (z : (Polynomial R)ˣ)
    (hz : Polynomial.derivative ((z : Polynomial R)) = 0)
    (hzinv : Polynomial.derivative ((((z⁻¹ : (Polynomial R)ˣ) : Polynomial R))) = 0) :
    PowerSeries.C (algebraMap ℚ (Polynomial R) (w : ℚ)) *
        coeffwiseUDerivative
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) z) +
      PowerSeries.X ^ 2 * PowerSeries.derivative
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) z) =
    -PowerSeries.X * (PowerSeries.C (Polynomial.X * (((z⁻¹ : (Polynomial R)ˣ) : Polynomial R))) +
        PowerSeries.C (algebraMap ℚ (Polynomial R) (1 / 2))) *
      weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) z := by
  classical
  set wS : Polynomial R := algebraMap ℚ (Polynomial R) (w : ℚ) with hwSdef
  set wInvS : Polynomial R := algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ)) with hwInvdef
  set zval : Polynomial R := (z : Polynomial R) with hzvaldef
  set zInv : Polynomial R := (((z⁻¹ : (Polynomial R)ˣ) : Polynomial R)) with hzInvdef
  set rC : PowerSeries (Polynomial R) := PowerSeries.C Polynomial.X with hrCdef
  set wC : PowerSeries (Polynomial R) := PowerSeries.C wS with hwCdef
  set wInvC : PowerSeries (Polynomial R) := PowerSeries.C wInvS with hwInvCdef
  set zC : PowerSeries (Polynomial R) := PowerSeries.C zval with hzCdef
  set zinvC : PowerSeries (Polynomial R) := PowerSeries.C zInv with hzinvCdef
  set halfC : PowerSeries (Polynomial R) :=
    PowerSeries.C (algebraMap ℚ (Polynomial R) (-1 / 2)) with hhalfCdef
  set aInv : PowerSeries (Polynomial R) := wInvC * PowerSeries.X with haInvdef
  set y : PowerSeries (Polynomial R) := rC * aInv with hydef
  set invY : PowerSeries (Polynomial R) := PowerSeries.invOfUnit (1 + y) 1 with hinvYdef
  set σ : PowerSeries (Polynomial R) := zC * aInv * invY with hσdef
  set LQ : PowerSeries ℚ := PowerSeries.mk fun k : ℕ =>
    if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)) with hLQdef
  set Lsub : PowerSeries (Polynomial R) := PowerSeries.subst y LQ with hLsubdef
  set Lpsub : PowerSeries (Polynomial R) :=
    PowerSeries.subst y (PowerSeries.derivative LQ) with hLpsubdef
  set corrSub : PowerSeries (Polynomial R) :=
    PowerSeries.subst σ (PowerSeries.derivative bernoulliCorrectionSeries) with hcorrdef
  set NF0 : PowerSeries (Polynomial R) :=
    weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) z with hNFdef
  have hw1S : wS * wInvS = 1 := by
    have hval : (w : ℚ) * (((w⁻¹ : ℚˣ) : ℚ)) = 1 := by
      exact_mod_cast Units.mul_inv w
    rw [hwSdef, hwInvdef, ← map_mul, hval, map_one]
  have hw1C : wC * wInvC = 1 := by
    rw [hwCdef, hwInvCdef, ← map_mul, hw1S]
    simp
  have h1 : wC * aInv = PowerSeries.X := by
    rw [haInvdef]
    linear_combination PowerSeries.X * hw1C
  have h2 : rC * wInvC * PowerSeries.X = y := by
    rw [hydef, haInvdef]
    ring
  have h3 : rC * PowerSeries.X = wC * y := by
    rw [hydef, haInvdef]
    linear_combination (-(rC * PowerSeries.X)) * hw1C
  have hy0 : PowerSeries.constantCoeff y = 0 := by
    simp only [hydef, haInvdef, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, mul_zero, zero_mul]
  have Hinv : (1 + y) * invY = 1 := by
    rw [hinvYdef]
    exact PowerSeries.mul_invOfUnit _ _ (by simp [hy0])
  have hL1 : Lsub + y * Lpsub = (1 + y).logOf := by
    have h := congrArg (PowerSeries.substAlgHom
      (PowerSeries.HasSubst.of_constantCoeff_zero hy0)) logRemainder_add_X_mul_derivative
    simp only [map_add, map_mul, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at h
    rw [subst_log_logOf y hy0] at h
    rw [hLsubdef, hLpsubdef, hLQdef]
    exact h
  have hL2 : (1 + y) * (1 + y).logOf - y = y * Lsub := by
    have h := congrArg (PowerSeries.substAlgHom
      (PowerSeries.HasSubst.of_constantCoeff_zero hy0)) one_add_X_mul_log_sub_X
    simp only [map_sub, map_add, map_mul, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at h
    rw [subst_log_logOf y hy0] at h
    rw [hLsubdef, hLQdef]
    exact h
  have HL : Lsub + y * (1 + y) * Lpsub = y := by
    linear_combination (1 + y) * hL1 + hL2
  have halg := stationaryGaussianTranslation_normalFactor_algebra
    PowerSeries.X rC wC wInvC zC zinvC halfC aInv y invY σ Lsub Lpsub corrSub
    h1 h2 h3 haInvdef hσdef Hinv HL
  have hD0 := weightedStationaryNormalFactor_coeffwise_derivative w z hz hzinv
  have hS0 := weightedStationaryNormalFactor_derivative w z
  rw [hD0, hS0]
  simp only [← hNFdef, ← hwInvdef, ← hwInvCdef, ← hrCdef, ← hzvaldef, ← hzCdef,
    ← hzInvdef, ← hzinvCdef, ← hhalfCdef, ← haInvdef, ← hydef, ← hinvYdef, ← hσdef,
    ← hLQdef, ← hLsubdef, ← hLpsubdef, ← hcorrdef, map_neg, map_mul]
  have hhalfpos : PowerSeries.C (algebraMap ℚ (Polynomial R) (1 / 2)) = -halfC := by
    rw [hhalfCdef,
      show algebraMap ℚ (Polynomial R) (1 / 2) =
        -algebraMap ℚ (Polynomial R) (-1 / 2) by
        rw [show (1 / 2 : ℚ) = -(-1 / 2) by norm_num, map_neg],
      map_neg]
  rw [hhalfpos]
  linear_combination NF0 * halg

end HodgeAtoms
