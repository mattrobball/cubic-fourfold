module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.log_remainder
public import HodgeAtoms.Nodes.«def».coeffwise_inner_derivative.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.rho_independence_criterion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.normal_factor_r_derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.normal_factor_s_derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.integrand_r_log_derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.integrand_log_derivative_algebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

public section

namespace HodgeAtoms

/-- The formal-root derivative of each coefficient of the exponent-zero, factor-one
one-root integrand over `Polynomial R` is the corresponding coefficient of
`∂_u Q_k - u Q_k / z`, where `Q_k` is the `k`-th coefficient of `t e^{-u t} J`. -/
@[blueprint "stationary_gaussian_series_unit.moment_root_independence.integrand_r_derivative_identity"]
theorem weightedStationaryIntegrand_rDerivative_identity {R : Type*} [CommRing R]
    [Algebra ℚ R] (w : ℚˣ) (z : Rˣ) (k i : ℕ) :
    Polynomial.derivative
        ((PowerSeries.coeff k
          (weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X
            (Units.map Polynomial.C.toMonoidHom z)
            (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X)
              (Units.map Polynomial.C.toMonoidHom z)) 0 1)).coeff i) =
      (Polynomial.derivative
          (PowerSeries.coeff k
            (PowerSeries.X *
              (PowerSeries.rescale (-Polynomial.X)
                  (PowerSeries.exp (Polynomial (Polynomial R))) *
                weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X
                  (Units.map Polynomial.C.toMonoidHom z)
                  (weightedStationaryNormalFactor (fun _ : Unit => w)
                    (fun _ => Polynomial.X) (Units.map Polynomial.C.toMonoidHom z)) 0 1))) -
        Polynomial.C (Polynomial.C (((z⁻¹ : Rˣ) : R))) *
          (Polynomial.X *
            PowerSeries.coeff k
              (PowerSeries.X *
                (PowerSeries.rescale (-Polynomial.X)
                    (PowerSeries.exp (Polynomial (Polynomial R))) *
                  weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X
                    (Units.map Polynomial.C.toMonoidHom z)
                    (weightedStationaryNormalFactor (fun _ : Unit => w)
                      (fun _ => Polynomial.X) (Units.map Polynomial.C.toMonoidHom z)) 0 1)))).coeff i := by
  classical
  set zS : (Polynomial R)ˣ := Units.map Polynomial.C.toMonoidHom z with hzSdef
  set zInvS : Polynomial R := (((zS⁻¹ : (Polynomial R)ˣ) : Polynomial R)) with hzInvdef
  set zvalS : Polynomial R := (zS : Polynomial R) with hzvaldef
  set wS : Polynomial R := algebraMap ℚ (Polynomial R) (w : ℚ) with hwSdef
  set wInvS : Polynomial R := algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ)) with hwInvdef
  set Eu : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R))) with hEudef
  set resE : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial (Polynomial R))) with hresdef
  set xE : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C wS) * PowerSeries.X ^ 2 * Eu with hxdef
  set NFv : PowerSeries (Polynomial R) :=
    weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) zS with hNFdef
  set J : PowerSeries (Polynomial (Polynomial R)) :=
    weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X zS NFv 0 1 with hJdef
  set aInvE : PowerSeries (Polynomial R) := PowerSeries.C wInvS * PowerSeries.X with haInvdef
  set yE : PowerSeries (Polynomial R) := PowerSeries.C Polynomial.X * aInvE with hydef
  set σE : PowerSeries (Polynomial R) :=
    PowerSeries.C zvalS * aInvE * PowerSeries.invOfUnit (1 + yE) 1 with hσdef
  set aHat : PowerSeries (Polynomial (Polynomial R)) := PowerSeries.subst xE aInvE with haHatdef
  set Y : PowerSeries (Polynomial (Polynomial R)) := PowerSeries.subst xE yE with hYdef
  set σhat : PowerSeries (Polynomial (Polynomial R)) := PowerSeries.subst xE σE with hσhatdef
  set LQ : PowerSeries ℚ := PowerSeries.mk fun k : ℕ =>
    if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)) with hLQdef
  set phaseE : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.mk fun k : ℕ =>
      if k = 0 then 0 else
        Polynomial.monomial (k + 2) (algebraMap ℚ (Polynomial R)
          (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) with hphaseEdef
  set phaseU : PowerSeries (Polynomial (Polynomial R)) :=
    coeffwiseUDerivative phaseE with hphaseUdef
  set eE : Polynomial R :=
    algebraMap ℚ (Polynomial R) (1 - 1 / 2 - ((0 : ℤ) : ℚ)) - Polynomial.X * zInvS with hedef
  set b1 : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C (-zInvS)) * phaseE with hb1def
  set invY : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.invOfUnit (1 + Y) 1 with hinvYdef
  set Lsub : PowerSeries (Polynomial (Polynomial R)) := PowerSeries.subst Y LQ with hLsubdef
  set Lpsub : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.subst Y (PowerSeries.derivative LQ) with hLpsubdef
  set corrSub : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.subst σhat (PowerSeries.derivative bernoulliCorrectionSeries) with hcorrdef
  set zinvC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C zInvS) with hzinvCdef
  set rC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C Polynomial.X) with hrCdef
  set wC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C wS) with hwCdef
  set wInvC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C wInvS) with hwInvCdef
  set zC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C zvalS) with hzCdef
  set halfC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (-1 / 2))) with hhalfCdef
  set eC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C eE) with heCdef
  have hzInvSval : zInvS = Polynomial.C (((z⁻¹ : Rˣ) : R)) := by
    simp [hzInvdef, hzSdef]
  have hzvalS_eq : zvalS = Polynomial.C (z : R) := by
    simp [hzvaldef, hzSdef]
  have halg : ∀ q : ℚ, algebraMap ℚ (Polynomial R) q =
      Polynomial.C (algebraMap ℚ R q) := by
    intro q
    rw [IsScalarTower.algebraMap_apply ℚ R (Polynomial R), Polynomial.algebraMap_apply,
      Algebra.algebraMap_self_apply]
  have hderiv_alg : ∀ q : ℚ, Polynomial.derivative (algebraMap ℚ (Polynomial R) q) = 0 := by
    intro q
    rw [halg, Polynomial.derivative_C]
  have hx0 : PowerSeries.constantCoeff xE = 0 := by simp [hxdef]
  have hxSubst : PowerSeries.HasSubst xE := PowerSeries.HasSubst.of_constantCoeff_zero hx0
  have ha0 : PowerSeries.constantCoeff aInvE = 0 := by simp [haInvdef]
  have hy0 : PowerSeries.constantCoeff yE = 0 := by simp [hydef, ha0]
  have hY0 : MvPowerSeries.constantCoeff Y = 0 := by
    rw [hYdef, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hx0]
    simp [hy0]
  have hY0' : PowerSeries.constantCoeff Y = 0 := hY0
  have hySubst : PowerSeries.HasSubst yE := PowerSeries.HasSubst.of_constantCoeff_zero hy0
  have hYSubst : PowerSeries.HasSubst Y := PowerSeries.HasSubst.of_constantCoeff_zero hY0
  have hs_mul : ∀ F G : PowerSeries (Polynomial R),
      PowerSeries.subst xE (F * G) = PowerSeries.subst xE F * PowerSeries.subst xE G := by
    intro F G
    rw [← PowerSeries.coe_substAlgHom hxSubst, map_mul, PowerSeries.coe_substAlgHom]
  have hs_add : ∀ F G : PowerSeries (Polynomial R),
      PowerSeries.subst xE (F + G) = PowerSeries.subst xE F + PowerSeries.subst xE G := by
    intro F G
    rw [← PowerSeries.coe_substAlgHom hxSubst, map_add, PowerSeries.coe_substAlgHom]
  have hs_neg : ∀ F : PowerSeries (Polynomial R),
      PowerSeries.subst xE (-F) = -PowerSeries.subst xE F := by
    intro F
    rw [← PowerSeries.coe_substAlgHom hxSubst, map_neg, PowerSeries.coe_substAlgHom]
  have hs_one : PowerSeries.subst xE (1 : PowerSeries (Polynomial R)) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hxSubst, map_one]
  have hs_C : ∀ c : Polynomial R, PowerSeries.subst xE (PowerSeries.C c) =
      PowerSeries.C (Polynomial.C c) := by
    intro c
    refine PowerSeries.ext fun k => ?_
    rw [PowerSeries.coeff_subst' hxSubst]
    simp only [PowerSeries.coeff_C]
    rw [finsum_eq_single (fun d : ℕ => (if d = 0 then c else 0) • PowerSeries.coeff k (xE ^ d))
      (0 : ℕ) (by intro d hd; simp [hd])]
    rcases k with _ | k <;>
      simp [Algebra.smul_def, PowerSeries.algebraMap_apply, Polynomial.algebraMap_apply]
  have hsubinv : PowerSeries.subst xE (PowerSeries.invOfUnit (1 + yE) 1) = invY := by
    have hunit : IsUnit (1 + Y : PowerSeries (Polynomial (Polynomial R))) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hY0'])
    apply hunit.mul_left_cancel
    have h1 : (1 + Y) * PowerSeries.subst xE (PowerSeries.invOfUnit (1 + yE) 1) = 1 := by
      rw [hYdef, ← hs_one, ← hs_add, ← hs_mul,
        PowerSeries.mul_invOfUnit _ _ (by simp [hy0])]
    rw [h1, hinvYdef, PowerSeries.mul_invOfUnit _ _ (by simp [hY0'])]
  have hsubcomp_y : ∀ F : PowerSeries ℚ,
      PowerSeries.subst xE (PowerSeries.subst yE F) = PowerSeries.subst Y F := by
    intro F
    rw [PowerSeries.subst_comp_subst_apply hySubst hxSubst, ← hYdef]
  have hsubcomp_σ : ∀ F : PowerSeries ℚ,
      PowerSeries.subst xE (PowerSeries.subst σE F) = PowerSeries.subst σhat F := by
    intro F
    have hσ0 : PowerSeries.constantCoeff σE = 0 := by simp [hσdef, ha0]
    rw [PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero hσ0) hxSubst, ← hσhatdef]
  have hu : coeffwiseUDerivative Eu = -(PowerSeries.X * Eu) := by
    rw [hEudef]
    have harg : (-Polynomial.X : Polynomial (Polynomial R)) =
        Polynomial.C (-1) * Polynomial.X := by
      simp only [map_neg, Polynomial.C_1]
      exact (neg_one_mul (Polynomial.X : Polynomial (Polynomial R))).symm
    rw [harg, coeffwiseUDerivative_rescale_exp]
    have hC1 : PowerSeries.C (Polynomial.C (-1 : Polynomial R)) = -1 := by
      simp only [map_neg, Polynomial.C_1, map_one]
    rw [hC1]
    ring
  have hJeq : J = PowerSeries.subst b1 (PowerSeries.exp (Polynomial (Polynomial R))) *
      PowerSeries.rescale (Polynomial.C eE * Polynomial.X)
        (PowerSeries.exp (Polynomial (Polynomial R))) *
        PowerSeries.subst xE NFv := by
    rw [hJdef, weightedStationaryIntegrand_eq, mul_one, ← hzInvdef, ← hphaseEdef, ← hb1def,
      ← hedef, ← hEudef, ← hxdef]
  have hphase0 : PowerSeries.constantCoeff phaseE = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hphaseEdef, PowerSeries.coeff_mk]
    simp
  have hb1const : PowerSeries.constantCoeff b1 = 0 := by simp [hb1def, hphase0]
  have hE1u : coeffwiseUDerivative
        (PowerSeries.subst b1 (PowerSeries.exp (Polynomial (Polynomial R)))) =
      (PowerSeries.C (Polynomial.C (-zInvS)) * phaseU) *
        PowerSeries.subst b1 (PowerSeries.exp (Polynomial (Polynomial R))) := by
    rw [coeffwiseUDerivative_subst_exp b1 hb1const]
    congr 1
    rw [hb1def, coeffwiseUDerivative_mul, coeffwiseUDerivative_C]
    simp only [Polynomial.derivative_C, map_zero, zero_mul, zero_add, ← hphaseUdef]
  have hE2u : coeffwiseUDerivative
        (PowerSeries.rescale (Polynomial.C eE * Polynomial.X)
          (PowerSeries.exp (Polynomial (Polynomial R)))) =
      (PowerSeries.C (Polynomial.C eE) * PowerSeries.X) *
        PowerSeries.rescale (Polynomial.C eE * Polynomial.X)
          (PowerSeries.exp (Polynomial (Polynomial R))) :=
    coeffwiseUDerivative_rescale_exp eE
  have hxU : coeffwiseUDerivative xE = -(PowerSeries.X * xE) := by
    rw [hxdef, coeffwiseUDerivative_mul, coeffwiseUDerivative_mul, coeffwiseUDerivative_C,
      coeffwiseUDerivative_X_pow, hu]
    simp only [Polynomial.derivative_C, map_zero, zero_mul, mul_zero, add_zero, zero_add]
    ring
  have hNFu : coeffwiseUDerivative (PowerSeries.subst xE NFv) =
      (-(PowerSeries.X * xE)) * (PowerSeries.subst xE NFv *
        ((-((rC * zinvC))) * Lpsub * (rC * wInvC) +
          halfC * invY * (rC * wInvC) +
          (-corrSub) * (zC * wInvC * invY +
            zC * aHat * (-(invY * invY) * (rC * wInvC))))) := by
    have h := coeffwiseUDerivative_subst NFv xE hx0
    rw [hxU, weightedStationaryNormalFactor_derivative w zS,
      PowerSeries.subst_mul hxSubst] at h
    rw [h]
    congr 1
    simp only [hs_add, hs_mul, hs_neg, hs_C, hsubinv, hsubcomp_y, hsubcomp_σ, ← haInvdef,
      ← hydef, ← hσdef, ← haHatdef,
      ← hYdef, ← hσhatdef, ← hwSdef, ← hwInvdef, ← hzvaldef, ← hwCdef, ← hwInvCdef,
      ← hzCdef, ← hrCdef, ← hzinvCdef, ← hhalfCdef, ← hcorrdef, ← hLsubdef, ← hLpsubdef,
      ← hLQdef, ← hzInvdef, ← hNFdef, map_neg, map_mul]
    ring
  have hJ_u : coeffwiseUDerivative J =
      J * ((-zinvC) * phaseU + eC * PowerSeries.X -
        PowerSeries.X * xE *
          ((-((rC * zinvC))) * Lpsub * (rC * wInvC) +
            halfC * invY * (rC * wInvC) +
            (-corrSub) * (zC * wInvC * invY +
              zC * aHat * (-(invY * invY) * (rC * wInvC))))) := by
    rw [hJeq, coeffwiseUDerivative_mul, coeffwiseUDerivative_mul, hE1u, hE2u, hNFu]
    simp only [map_neg, ← hzinvCdef]
    ring
  have hw1 : wInvC * wC = 1 := by
    have hval : (((w⁻¹ : ℚˣ) : ℚ)) * (w : ℚ) = 1 := by
      exact_mod_cast Units.inv_mul w
    have hwS1 : wInvS * wS = 1 := by
      rw [hwInvdef, hwSdef, ← map_mul, hval, map_one]
    simp only [hwInvCdef, hwCdef, ← map_mul, hwS1]
    simp
  have haHat_eq : aHat = wInvC * xE := by
    rw [haHatdef, haInvdef, hs_mul, hs_C, PowerSeries.subst_X hxSubst, ← hwInvCdef]
  have R1 : (1 + Y) * invY = 1 := by
    rw [hinvYdef]
    exact PowerSeries.mul_invOfUnit _ _ (by simp [hY0'])
  have R2 : σhat = zC * aHat * invY := by
    rw [hσhatdef, hσdef, hs_mul, hs_mul, hs_C, ← haHatdef, hsubinv, ← hzCdef]
  have R3 : Y = rC * aHat := by
    rw [hYdef, hydef, hs_mul, hs_C, ← haHatdef, ← hrCdef]
  have R4 : aHat = PowerSeries.X ^ 2 * Eu := by
    rw [haHat_eq, hxdef]
    linear_combination (PowerSeries.X ^ 2 * Eu) * hw1
  have R5 : xE = wC * aHat := by
    rw [haHat_eq]
    linear_combination (-xE) * hw1
  have R6 : wC * wInvC = 1 := by
    rw [mul_comm]
    exact hw1
  have R9 : 2 * halfC = -1 := by
    have h2S : (2 : Polynomial R) * algebraMap ℚ (Polynomial R) (-1 / 2) = -1 := by
      rw [show (2 : Polynomial R) = algebraMap ℚ (Polynomial R) 2 from
          (map_ofNat (algebraMap ℚ (Polynomial R)) 2).symm, ← map_mul,
        show (2 : ℚ) * (-1 / 2) = -1 by norm_num]
      simp only [map_neg, map_one]
    have key := congrArg (fun t : Polynomial R => PowerSeries.C (Polynomial.C t)) h2S
    simp only [map_mul, map_neg, map_one, map_ofNat] at key
    rw [← hhalfCdef] at key
    exact key
  have R11 : eC = -halfC - rC * zinvC := by
    have h1 : algebraMap ℚ (Polynomial R) (1 - 1 / 2 - ((0 : ℤ) : ℚ)) =
        -algebraMap ℚ (Polynomial R) (-1 / 2) := by
      rw [show (1 - 1 / 2 - ((0 : ℤ) : ℚ)) = -(-1 / 2) by norm_num, map_neg]
    rw [heCdef, hedef, h1]
    simp only [map_sub, map_mul, map_neg, ← hhalfCdef, ← hrCdef, ← hzinvCdef]
  have hL1 : Lsub + Y * Lpsub = (1 + Y).logOf := by
    have h := congrArg (PowerSeries.substAlgHom hYSubst) logRemainder_add_X_mul_derivative
    simp only [map_add, map_mul, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at h
    rw [subst_log_logOf Y hY0'] at h
    exact h
  have hL2 : (1 + Y) * (1 + Y).logOf - Y = Y * Lsub := by
    have h := congrArg (PowerSeries.substAlgHom hYSubst) one_add_X_mul_log_sub_X
    simp only [map_sub, map_add, map_mul, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at h
    rw [subst_log_logOf Y hY0'] at h
    exact h
  have hEu : Eu * resE = 1 := by
    rw [hEudef, hresdef, PowerSeries.exp_mul_exp_eq_exp_add]
    simp only [neg_add_cancel]
    refine PowerSeries.ext fun k => ?_
    rcases k with _ | k <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have halg2 : ∀ q : ℚ, algebraMap ℚ (Polynomial (Polynomial R)) q =
      Polynomial.C (algebraMap ℚ (Polynomial R) q) := by
    intro q
    rw [IsScalarTower.algebraMap_apply ℚ (Polynomial R) (Polynomial (Polynomial R)),
      Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hphase : phaseU = PowerSeries.C Polynomial.X * resE - PowerSeries.C Polynomial.X := by
    refine PowerSeries.ext fun k => ?_
    rcases k with _ | k
    · simp only [hphaseUdef, coeffwiseUDerivative_coeff, hphaseEdef, PowerSeries.coeff_mk,
        if_pos rfl, map_zero, map_sub, hresdef, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
        PowerSeries.coeff_exp, PowerSeries.coeff_C]
      simp
    · have hcast : algebraMap ℚ (Polynomial R) (((k + 2 : ℕ) : ℚ) / ((k + 3).factorial : ℚ)) *
          ((k + 3 : ℕ) : Polynomial R) =
          algebraMap ℚ (Polynomial R) (1 / ((k + 1 : ℕ).factorial : ℚ)) := by
        rw [show ((k + 3 : ℕ) : Polynomial R) =
            algebraMap ℚ (Polynomial R) ((k + 3 : ℕ) : ℚ) from
            (map_natCast (algebraMap ℚ (Polynomial R)) (k + 3)).symm, ← map_mul]
        congr 1
        rw [show (k + 3).factorial = (k + 3) * (k + 2).factorial from Nat.factorial_succ (k + 2),
          show (k + 2).factorial = (k + 2) * (k + 1).factorial from Nat.factorial_succ (k + 1)]
        push_cast
        field_simp
      simp only [hphaseUdef, coeffwiseUDerivative_coeff, hphaseEdef, PowerSeries.coeff_mk,
        show ¬ (k + 1 = 0) by omega, if_false, Polynomial.derivative_monomial,
        show k + 1 + 2 - 1 = k + 2 from by omega, map_sub, PowerSeries.coeff_C_mul, hresdef,
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_C, sub_zero]
      rw [hcast, halg2, ← Polynomial.C_mul_X_pow_eq_monomial]
      ring
  have hD := weightedStationaryIntegrand_logDeriv_algebra PowerSeries.X
    (PowerSeries.C Polynomial.X) Eu resE phaseU aHat Y invY Lsub Lpsub (1 + Y).logOf corrSub
    σhat xE zinvC rC wC wInvC zC halfC eC R1 R2 R3 R4 R5 R6 R9 R11 hL1 hL2 hEu hphase
  have hB : coeffwiseInnerDerivative J =
      J * (-(zinvC * PowerSeries.C Polynomial.X * PowerSeries.X) +
        ((-zinvC) * Lsub + (-((rC * zinvC))) * Lpsub * aHat +
          halfC * invY * aHat + (-corrSub) * (-(σhat * aHat * invY)))) := by
    have h := weightedStationaryIntegrand_innerDerivative w z
    rw [← hzSdef, ← hzInvdef, ← hzvaldef, ← hwSdef, ← hwInvdef, ← hEudef, ← hxdef,
      ← haInvdef, ← hydef, ← hσdef, ← hNFdef, ← hJdef, ← haHatdef, ← hYdef, ← hσhatdef,
      ← hLQdef, ← hLsubdef, ← hLpsubdef, ← hcorrdef, ← hinvYdef, ← hzinvCdef, ← hrCdef,
      ← hhalfCdef] at h
    exact h
  have hPS : coeffwiseInnerDerivative J =
      PowerSeries.X * (coeffwiseUDerivative (Eu * J) -
        zinvC * (PowerSeries.C Polynomial.X * (Eu * J))) := by
    rw [hB, coeffwiseUDerivative_mul, hu, hJ_u, hD]
    ring
  rw [← hzInvSval]
  rcases k with _ | m
  · have hcoeff0pow_b1 : ∀ d : ℕ, d ≠ 0 → PowerSeries.coeff 0 (b1 ^ d) = 0 := by
      intro d hd
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hb1const, zero_pow hd]
    have hcoeff0pow_xE : ∀ d : ℕ, d ≠ 0 → PowerSeries.coeff 0 (xE ^ d) = 0 := by
      intro d hd
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hx0, zero_pow hd]
    have hE10 : PowerSeries.coeff 0
        (PowerSeries.subst b1 (PowerSeries.exp (Polynomial (Polynomial R)))) = 1 := by
      rw [PowerSeries.coeff_subst'
        (PowerSeries.HasSubst.of_constantCoeff_zero hb1const),
        finsum_eq_single (fun d : ℕ => PowerSeries.coeff d
          (PowerSeries.exp (Polynomial (Polynomial R))) • PowerSeries.coeff 0 (b1 ^ d)) (0 : ℕ)
          (by intro d hd; rw [hcoeff0pow_b1 d hd, smul_zero])]
      simp [Algebra.smul_def, PowerSeries.coeff_exp]
    have hE20 : PowerSeries.coeff 0
        (PowerSeries.rescale (Polynomial.C eE * Polynomial.X)
          (PowerSeries.exp (Polynomial (Polynomial R)))) = 1 := by
      simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    have hNF0coeff : PowerSeries.coeff 0 NFv = 1 := by
      have hL0 : PowerSeries.constantCoeff LQ = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hLQdef, PowerSeries.coeff_mk]
        simp
      have hconstX : MvPowerSeries.constantCoeff (PowerSeries.X : PowerSeries (Polynomial R)) = 0 :=
        PowerSeries.constantCoeff_X
      have hy0' : MvPowerSeries.constantCoeff
          (PowerSeries.C Polynomial.X * (PowerSeries.C
            (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X)) = 0 := by
        simp only [map_mul, hconstX, mul_zero, zero_mul]
      have hroot0' : MvPowerSeries.constantCoeff
          (PowerSeries.C (-Polynomial.X * (((zS⁻¹ : (Polynomial R)ˣ) : Polynomial R))) *
            PowerSeries.subst (PowerSeries.C Polynomial.X * (PowerSeries.C
              (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X)) LQ) = 0 := by
        simp only [map_mul, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hy0', hL0,
          map_zero, mul_zero]
      have hσ0' : MvPowerSeries.constantCoeff
          (PowerSeries.C (zS : Polynomial R) * (PowerSeries.C
              (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X) *
            PowerSeries.invOfUnit (1 + (PowerSeries.C Polynomial.X * (PowerSeries.C
              (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) 1) = 0 := by
        simp only [map_mul, hconstX, mul_zero, zero_mul]
      have hMv : MvPowerSeries.constantCoeff NFv = 1 := by
        rw [hNFdef, weightedStationaryNormalFactor_unit_eq]
        dsimp only
        rw [← hLQdef, map_mul, map_mul,
          PowerSeries.constantCoeff_subst_of_constantCoeff_zero hroot0',
          PowerSeries.constantCoeff_subst_of_constantCoeff_zero hy0',
          PowerSeries.constantCoeff_subst_of_constantCoeff_zero hσ0']
        simp [PowerSeries.constantCoeff_exp, PowerSeries.binomialSeries_constantCoeff,
          bernoulliStirlingStationaryExpansion_constantCoeff]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hMv
    have hS0 : PowerSeries.coeff 0 (PowerSeries.subst xE NFv) = 1 := by
      rw [PowerSeries.coeff_subst' hxSubst,
        finsum_eq_single (fun d : ℕ => PowerSeries.coeff d NFv •
          PowerSeries.coeff 0 (xE ^ d)) (0 : ℕ)
          (by intro d hd; rw [hcoeff0pow_xE d hd, smul_zero])]
      simp [Algebra.smul_def, hNF0coeff]
    have hJ0 : PowerSeries.coeff 0 J = 1 := by
      rw [hJeq]
      simp only [PowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, hE10,
        hE20, hS0, mul_one]
    have hX0 : PowerSeries.coeff 0 (PowerSeries.X * (Eu * J)) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [map_mul, PowerSeries.constantCoeff_X, zero_mul]
    simp only [hJ0, hX0, Polynomial.coeff_one, apply_ite, map_zero, mul_zero, sub_self,
      Polynomial.coeff_zero]
    split_ifs <;> simp
  · have h2 : (PowerSeries.coeff (m + 1) (coeffwiseInnerDerivative J)).coeff i =
        (PowerSeries.coeff (m + 1) (PowerSeries.X *
          (coeffwiseUDerivative (Eu * J) -
            zinvC *
              (PowerSeries.C Polynomial.X * (Eu * J))))).coeff i :=
      congrArg (fun G => (PowerSeries.coeff (m + 1) G).coeff i) hPS
    rw [PowerSeries.coeff_succ_X_mul] at h2
    rw [hzinvCdef] at h2
    simp only [map_sub, coeffwiseUDerivative_coeff, PowerSeries.coeff_C_mul,
      Polynomial.coeff_sub] at h2
    rw [← coeffwiseInnerDerivative_coeff_coeff, PowerSeries.coeff_succ_X_mul,
      Polynomial.coeff_sub]
    exact h2
