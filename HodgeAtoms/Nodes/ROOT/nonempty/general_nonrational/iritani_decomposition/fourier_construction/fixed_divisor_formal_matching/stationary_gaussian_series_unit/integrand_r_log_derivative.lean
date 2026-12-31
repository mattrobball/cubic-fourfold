module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.«def».coeffwise_inner_derivative.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.normal_factor_r_derivative
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- The inner r-derivative of the one-root integrand is the integrand times its
r-logarithmic derivative. -/
@[blueprint "stationary_gaussian_series_unit.integrand_r_log_derivative"]
theorem weightedStationaryIntegrand_innerDerivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (w : ℚˣ) (z : Rˣ) :
    coeffwiseInnerDerivative (weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X (Units.map Polynomial.C.toMonoidHom z)
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) (Units.map Polynomial.C.toMonoidHom z)) 0 1) =
      weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X (Units.map Polynomial.C.toMonoidHom z)
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) (Units.map Polynomial.C.toMonoidHom z)) 0 1 * (-(((PowerSeries.C (Polynomial.C (((Units.map Polynomial.C.toMonoidHom z)⁻¹ : (Polynomial R)ˣ) : Polynomial R)))) * (PowerSeries.C Polynomial.X) * PowerSeries.X) + ((-((PowerSeries.C (Polynomial.C (((Units.map Polynomial.C.toMonoidHom z)⁻¹ : (Polynomial R)ˣ) : Polynomial R))))) * (PowerSeries.subst (PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (w : ℚ))) * PowerSeries.X ^ 2 * (PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R))))) (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)))) + (-(((PowerSeries.C (Polynomial.C Polynomial.X)) * (PowerSeries.C (Polynomial.C (((Units.map Polynomial.C.toMonoidHom z)⁻¹ : (Polynomial R)ˣ) : Polynomial R)))))) * (PowerSeries.subst (PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (w : ℚ))) * PowerSeries.X ^ 2 * (PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R))))) (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) (PowerSeries.derivative (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))))) * (PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (w : ℚ))) * PowerSeries.X ^ 2 * (PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R))))) (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X)) +
          (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (-1 / 2)))) * (PowerSeries.invOfUnit (1 + (PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (w : ℚ))) * PowerSeries.X ^ 2 * (PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R))))) (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X)))) 1) * (PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (w : ℚ))) * PowerSeries.X ^ 2 * (PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R))))) (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X)) +
          (-((PowerSeries.subst (PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (w : ℚ))) * PowerSeries.X ^ 2 * (PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R))))) (PowerSeries.C ((Units.map Polynomial.C.toMonoidHom z) : Polynomial R) * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X) * PowerSeries.invOfUnit (1 + (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) 1)) (PowerSeries.derivative bernoulliCorrectionSeries)))) * (-((PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (w : ℚ))) * PowerSeries.X ^ 2 * (PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R))))) (PowerSeries.C ((Units.map Polynomial.C.toMonoidHom z) : Polynomial R) * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X) * PowerSeries.invOfUnit (1 + (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) 1)) * (PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (w : ℚ))) * PowerSeries.X ^ 2 * (PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R))))) (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X)) * (PowerSeries.invOfUnit (1 + (PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (w : ℚ))) * PowerSeries.X ^ 2 * (PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R))))) (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X)))) 1))))) := by
  classical
  set zS : (Polynomial R)ˣ := Units.map Polynomial.C.toMonoidHom z with hzSdef
  set zInvS : Polynomial R := (((zS⁻¹ : (Polynomial R)ˣ) : Polynomial R)) with hzInvdef
  set zvalS : Polynomial R := (zS : Polynomial R) with hzvaldef
  set wS : Polynomial R := algebraMap ℚ (Polynomial R) (w : ℚ) with hwSdef
  set wInvS : Polynomial R := algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ)) with hwInvdef
  set Eu : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R))) with hEudef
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
  set wInvC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C wInvS) with hwInvCdef
  set zC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C zvalS) with hzCdef
  set halfC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (-1 / 2))) with hhalfCdef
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
  have hzInvDeriv : Polynomial.derivative zInvS = 0 := by simp [hzInvSval]
  have hinnerC : ∀ c : Polynomial R, innerCoefficientDerivative (Polynomial.C c) =
      Polynomial.C (Polynomial.derivative c) := by
    intro c
    refine Polynomial.ext fun i => ?_
    simp only [innerCoefficientDerivative_coeff, Polynomial.coeff_C]
    split_ifs <;> simp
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
  have hphase0 : PowerSeries.constantCoeff phaseE = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hphaseEdef, PowerSeries.coeff_mk]
    simp
  have hb1const : PowerSeries.constantCoeff b1 = 0 := by simp [hb1def, hphase0]
  have hb1Subst : PowerSeries.HasSubst b1 :=
    PowerSeries.HasSubst.of_constantCoeff_zero hb1const
  have hDphase : coeffwiseInnerDerivative phaseE = 0 := by
    refine PowerSeries.ext fun k => ?_
    rw [coeffwiseInnerDerivative_coeff, hphaseEdef, PowerSeries.coeff_mk]
    split_ifs with hk
    · refine Polynomial.ext fun i => ?_
      simp [innerCoefficientDerivative_coeff]
    · refine Polynomial.ext fun i => ?_
      simp only [innerCoefficientDerivative_coeff, Polynomial.coeff_monomial,
        Finsupp.single_apply]
      split_ifs <;> simp only [hderiv_alg, map_zero, Polynomial.coeff_zero]
  have hDb1 : coeffwiseInnerDerivative b1 = 0 := by
    rw [hb1def, coeffwiseInnerDerivative_mul, coeffwiseInnerDerivative_C, hinnerC, hDphase]
    simp only [Polynomial.derivative_neg, hzInvDeriv, neg_zero, map_zero, zero_mul, mul_zero,
      add_zero]
  have hE1 : coeffwiseInnerDerivative
        (PowerSeries.subst b1 (PowerSeries.exp (Polynomial (Polynomial R)))) = 0 := by
    rw [coeffwiseInnerDerivative_subst_exp b1 hb1Subst, hDb1, mul_zero]
  have hEc : innerCoefficientDerivative (Polynomial.C eE) = Polynomial.C (-zInvS) := by
    rw [hinnerC]
    congr 1
    rw [hedef, Polynomial.derivative_sub, hderiv_alg, Polynomial.derivative_mul,
      Polynomial.derivative_X, hzInvDeriv]
    simp
  have hinnerX : innerCoefficientDerivative (Polynomial.X : Polynomial (Polynomial R)) = 0 := by
    refine Polynomial.ext fun i => ?_
    simp only [innerCoefficientDerivative_coeff, Polynomial.coeff_X]
    split_ifs <;> simp
  have hinnerp : innerCoefficientDerivative (Polynomial.C eE * Polynomial.X) =
      Polynomial.C (-zInvS) * Polynomial.X := by
    rw [innerCoefficientDerivative_mul, hEc, hinnerX, mul_zero, add_zero]
  have hE2 : coeffwiseInnerDerivative
        (PowerSeries.rescale (Polynomial.C eE * Polynomial.X)
          (PowerSeries.exp (Polynomial (Polynomial R)))) =
      (-(zinvC * PowerSeries.C Polynomial.X * PowerSeries.X)) *
        PowerSeries.rescale (Polynomial.C eE * Polynomial.X)
          (PowerSeries.exp (Polynomial (Polynomial R))) := by
    rw [coeffwiseInnerDerivative_rescale_exp, hinnerp]
    simp only [map_mul, map_neg, ← hzinvCdef]
    ring
  have hEu0 : coeffwiseInnerDerivative Eu = 0 := by
    have hnegX : innerCoefficientDerivative (-Polynomial.X : Polynomial (Polynomial R)) = 0 := by
      refine Polynomial.ext fun i => ?_
      simp only [innerCoefficientDerivative_coeff, Polynomial.coeff_neg, Polynomial.coeff_X]
      split_ifs <;> simp
    rw [hEudef, coeffwiseInnerDerivative_rescale_exp, hnegX]
    simp
  have hxD : coeffwiseInnerDerivative xE = 0 := by
    have hinnerCw : innerCoefficientDerivative (Polynomial.C wS) = 0 := by
      rw [hinnerC, hwSdef, hderiv_alg, map_zero]
    rw [hxdef, coeffwiseInnerDerivative_mul, coeffwiseInnerDerivative_mul,
      coeffwiseInnerDerivative_C]
    simp only [hinnerCw, map_zero, coeffwiseInnerDerivative_X_pow, hEu0, zero_mul, mul_zero,
      add_zero, zero_add]
  have hJeq : J = PowerSeries.subst b1 (PowerSeries.exp (Polynomial (Polynomial R))) *
      PowerSeries.rescale (Polynomial.C eE * Polynomial.X)
        (PowerSeries.exp (Polynomial (Polynomial R))) *
        PowerSeries.subst xE NFv := by
    rw [hJdef, weightedStationaryIntegrand_eq, mul_one, ← hzInvdef, ← hphaseEdef, ← hb1def,
      ← hedef, ← hEudef, ← hxdef]
  have hS : coeffwiseInnerDerivative (PowerSeries.subst xE NFv) =
      PowerSeries.subst xE NFv *
        ((-zinvC) * Lsub + (-((rC * zinvC))) * Lpsub * aHat +
          halfC * invY * aHat + (-corrSub) * (-(σhat * aHat * invY))) := by
    have hz0 : Polynomial.derivative (zS : Polynomial R) = 0 := by
      rw [← hzvaldef, hzvalS_eq]
      simp
    have hzinv0 : Polynomial.derivative (((zS⁻¹ : (Polynomial R)ˣ) : Polynomial R)) = 0 := by
      rw [← hzInvdef, hzInvSval]
      simp
    rw [coeffwiseInnerDerivative_subst NFv xE hxSubst, hxD, mul_zero, add_zero,
      weightedStationaryNormalFactor_coeffwise_derivative w zS hz0 hzinv0, hs_mul]
    congr 1
    simp only [hs_add, hs_mul, hs_neg, hs_C, hsubinv, hsubcomp_y, hsubcomp_σ, ← haInvdef,
      ← hydef, ← hσdef, ← haHatdef, ← hYdef, ← hσhatdef, ← hwInvdef, ← hzvaldef,
      ← hwInvCdef, ← hzCdef, ← hrCdef, ← hzinvCdef, ← hhalfCdef, ← hcorrdef, ← hLsubdef,
      ← hLpsubdef, ← hLQdef, ← hzInvdef, map_neg, map_mul, PowerSeries.subst_X hxSubst]
    ring
  rw [hJeq, coeffwiseInnerDerivative_mul, coeffwiseInnerDerivative_mul, hE1, hE2, hS]
  ring

end HodgeAtoms
