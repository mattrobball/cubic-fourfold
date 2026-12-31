module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.log_remainder
import TauCeti.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- The formal s-derivative of the one-root normal factor at the formal root
`Polynomial.X`: the normal factor times the sum of the logarithmic derivatives of its
three factors with respect to the series variable. -/
@[blueprint "stationary_gaussian_series_unit.normal_factor_s_derivative"]
theorem weightedStationaryNormalFactor_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (w : ℚˣ) (z : (Polynomial R)ˣ) :
    PowerSeries.derivative
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) z) =
      weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) z *
        (PowerSeries.C (-Polynomial.X * (((z⁻¹ : (Polynomial R)ˣ) : Polynomial R))) * PowerSeries.subst (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X)) (PowerSeries.derivative (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)))) * (PowerSeries.C Polynomial.X * PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ)))) +
          PowerSeries.C (algebraMap ℚ (Polynomial R) (-1 / 2)) * PowerSeries.invOfUnit (1 + (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) 1 * (PowerSeries.C Polynomial.X * PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ)))) +
          (-PowerSeries.subst (PowerSeries.C (z : Polynomial R) * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X) * PowerSeries.invOfUnit (1 + (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) 1) (PowerSeries.derivative bernoulliCorrectionSeries)) *
            (PowerSeries.C (z : Polynomial R) *
                PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.invOfUnit (1 + (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) 1 +
              PowerSeries.C (z : Polynomial R) * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X) *
                (-(PowerSeries.invOfUnit (1 + (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) 1 * PowerSeries.invOfUnit (1 + (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) 1) * (PowerSeries.C Polynomial.X * PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))))))) := by
  classical
  set wInvS : Polynomial R := algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ)) with hwInvdef
  set zInv : Polynomial R := (((z⁻¹ : (Polynomial R)ˣ) : Polynomial R)) with hzInvdef
  set aInv : PowerSeries (Polynomial R) := PowerSeries.C wInvS * PowerSeries.X with haInvdef
  set y : PowerSeries (Polynomial R) := PowerSeries.C Polynomial.X * aInv with hydef
  set σ : PowerSeries (Polynomial R) :=
    PowerSeries.C (z : Polynomial R) * aInv * PowerSeries.invOfUnit (1 + y) 1 with hσdef
  set LQ : PowerSeries ℚ := PowerSeries.mk fun k : ℕ =>
    if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)) with hLQdef
  set rootPhase : PowerSeries (Polynomial R) :=
    PowerSeries.C (-Polynomial.X * zInv) * PowerSeries.subst y LQ with hrpdef
  have hmul : ∀ f g : PowerSeries (Polynomial R),
      PowerSeries.derivative (f * g) =
        PowerSeries.derivative f * g + f * PowerSeries.derivative g := by
    intro f g
    have h := PowerSeries.derivativeFun_mul f g
    show PowerSeries.derivativeFun (f * g) =
      PowerSeries.derivativeFun f * g + f * PowerSeries.derivativeFun g
    rw [h]
    simp only [smul_eq_mul]
    ring
  have hadd : ∀ f g : PowerSeries (Polynomial R),
      PowerSeries.derivative (f + g) =
        PowerSeries.derivative f + PowerSeries.derivative g :=
    fun f g => map_add PowerSeries.derivative f g
  have ha0 : PowerSeries.constantCoeff aInv = 0 := by simp [haInvdef]
  have hy0 : PowerSeries.constantCoeff y = 0 := by simp [hydef, ha0]
  have hL0 : PowerSeries.constantCoeff LQ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hLQdef, PowerSeries.coeff_mk]
    simp
  have hroot0 : MvPowerSeries.constantCoeff rootPhase = 0 := by
    rw [hrpdef, map_mul, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hy0, hL0, map_zero, mul_zero]
  have hσ0 : PowerSeries.constantCoeff σ = 0 := by simp [hσdef, ha0]
  have hySubst : PowerSeries.HasSubst y := PowerSeries.HasSubst.of_constantCoeff_zero hy0
  have hσSubst : PowerSeries.HasSubst σ := PowerSeries.HasSubst.of_constantCoeff_zero hσ0
  have hrootSubst : PowerSeries.HasSubst rootPhase :=
    PowerSeries.HasSubst.of_constantCoeff_zero hroot0
  have h1y1 : PowerSeries.constantCoeff (1 + y) = 1 := by simp [hy0]
  have hs_mul : ∀ (q : PowerSeries (Polynomial R)) (hq : PowerSeries.HasSubst q)
      (F G : PowerSeries (Polynomial R)),
      PowerSeries.subst q (F * G) = PowerSeries.subst q F * PowerSeries.subst q G := by
    intro q hq F G
    rw [← PowerSeries.coe_substAlgHom hq, map_mul, PowerSeries.coe_substAlgHom]
  have hs_add : ∀ (q : PowerSeries (Polynomial R)) (hq : PowerSeries.HasSubst q)
      (F G : PowerSeries (Polynomial R)),
      PowerSeries.subst q (F + G) = PowerSeries.subst q F + PowerSeries.subst q G := by
    intro q hq F G
    rw [← PowerSeries.coe_substAlgHom hq, map_add, PowerSeries.coe_substAlgHom]
  have hs_one : ∀ (q : PowerSeries (Polynomial R)) (hq : PowerSeries.HasSubst q),
      PowerSeries.subst q (1 : PowerSeries (Polynomial R)) = 1 := by
    intro q hq
    rw [← PowerSeries.coe_substAlgHom hq, map_one]
  have hDaInv : PowerSeries.derivative aInv = PowerSeries.C wInvS := by
    rw [haInvdef, hmul, PowerSeries.derivative_C, PowerSeries.derivative_X]
    simp
  have hDy : PowerSeries.derivative y =
      PowerSeries.C Polynomial.X * PowerSeries.C wInvS := by
    rw [hydef, hmul, PowerSeries.derivative_C, hDaInv]
    simp
  have hinv_mul : PowerSeries.invOfUnit (1 + y) 1 * (1 + y) = 1 :=
    PowerSeries.invOfUnit_mul _ _ (by simp [h1y1])
  have hinv_mul' : (1 + y) * PowerSeries.invOfUnit (1 + y) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp [h1y1])
  have hDinv : PowerSeries.derivative (PowerSeries.invOfUnit (1 + y) 1) =
      -PowerSeries.invOfUnit (1 + y) 1 *
        (PowerSeries.C Polynomial.X * PowerSeries.C wInvS) *
          PowerSeries.invOfUnit (1 + y) 1 := by
    have hprod : PowerSeries.derivative ((1 + y) * PowerSeries.invOfUnit (1 + y) 1) = 0 := by
      rw [hinv_mul', PowerSeries.derivative_one]
    rw [hmul, hadd, hDy, PowerSeries.derivative_one] at hprod
    simp only [zero_add] at hprod
    linear_combination (PowerSeries.invOfUnit (1 + y) 1) * hprod -
      (PowerSeries.derivative (PowerSeries.invOfUnit (1 + y) 1)) * hinv_mul
  have hDσ : PowerSeries.derivative σ =
      PowerSeries.C (z : Polynomial R) * PowerSeries.C wInvS *
          PowerSeries.invOfUnit (1 + y) 1 +
        PowerSeries.C (z : Polynomial R) * aInv *
          (-PowerSeries.invOfUnit (1 + y) 1 *
            (PowerSeries.C Polynomial.X * PowerSeries.C wInvS) *
              PowerSeries.invOfUnit (1 + y) 1) := by
    rw [hσdef, hmul, hmul, PowerSeries.derivative_C, hDaInv, hDinv]
    ring
  have hchainQ : ∀ (F : PowerSeries ℚ) (q : PowerSeries (Polynomial R))
      (hq : PowerSeries.HasSubst q),
      PowerSeries.derivative (PowerSeries.subst q F) =
        PowerSeries.subst q (PowerSeries.derivative F) * PowerSeries.derivative q := by
    intro F q hq
    have hd : ∀ G : PowerSeries ℚ,
        PowerSeries.derivative (PowerSeries.map (algebraMap ℚ (Polynomial R)) G) =
          PowerSeries.map (algebraMap ℚ (Polynomial R)) (PowerSeries.derivative G) := by
      intro G
      refine PowerSeries.ext fun k => ?_
      simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_map, map_mul, map_add,
        map_natCast, map_one]
    rw [subst_map_algebraMap F q hq, PowerSeries.derivative_subst hq, hd,
      ← subst_map_algebraMap (PowerSeries.derivative F) q hq]
  have hDL : PowerSeries.derivative (PowerSeries.subst y LQ) =
      PowerSeries.subst y (PowerSeries.derivative LQ) *
        (PowerSeries.C Polynomial.X * PowerSeries.C wInvS) := by
    rw [hchainQ LQ y hySubst, hDy]
  have hDStir : PowerSeries.derivative
        (PowerSeries.subst σ bernoulliStirlingStationaryExpansion) =
      PowerSeries.subst σ (PowerSeries.derivative bernoulliStirlingStationaryExpansion) *
        PowerSeries.derivative σ := hchainQ _ _ hσSubst
  have hBin' : PowerSeries.subst y (PowerSeries.derivative
        (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ))) =
      PowerSeries.C (algebraMap ℚ (Polynomial R) (-1 / 2)) *
        PowerSeries.subst y (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ)) *
          PowerSeries.invOfUnit (1 + y) 1 := by
    have hunit : IsUnit (1 + y : PowerSeries (Polynomial R)) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [h1y1])
    apply hunit.mul_left_cancel
    have h1 : (1 + y) * PowerSeries.subst y (PowerSeries.derivative
          (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ))) =
        PowerSeries.subst y ((1 + PowerSeries.X) * PowerSeries.derivative
          (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ))) := by
      rw [hs_mul y hySubst, hs_add y hySubst, hs_one y hySubst, PowerSeries.subst_X hySubst]
    rw [h1, PowerSeries.one_add_X_mul_derivative_binomialSeries]
    have hsmul : PowerSeries.subst y ((-1 / 2 : ℚ) •
        PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ)) =
        PowerSeries.C (algebraMap ℚ (Polynomial R) (-1 / 2)) *
          PowerSeries.subst y (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ)) := by
      rw [Algebra.smul_def, PowerSeries.algebraMap_apply, hs_mul y hySubst]
      congr 1
      exact PowerSeries.subst_C _
    rw [hsmul]
    linear_combination
      -(PowerSeries.C (algebraMap ℚ (Polynomial R) (-1 / 2)) *
        PowerSeries.subst y (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ))) *
          hinv_mul'
  have hDBin : PowerSeries.derivative
        (PowerSeries.subst y (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ))) =
      PowerSeries.subst y (PowerSeries.derivative
        (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ))) *
          (PowerSeries.C Polynomial.X * PowerSeries.C wInvS) := by
    rw [PowerSeries.derivative_subst hySubst, hDy]
  have hStir' : PowerSeries.subst σ (PowerSeries.derivative
        bernoulliStirlingStationaryExpansion) =
      -PowerSeries.subst σ bernoulliStirlingStationaryExpansion *
        PowerSeries.subst σ (PowerSeries.derivative bernoulliCorrectionSeries) := by
    rw [derivative_bernoulliStirlingStationaryExpansion,
      ← PowerSeries.coe_substAlgHom hσSubst, map_mul, map_neg,
      PowerSeries.coe_substAlgHom]
  have hDroot : PowerSeries.derivative rootPhase =
      PowerSeries.C (-Polynomial.X * zInv) *
        (PowerSeries.subst y (PowerSeries.derivative LQ) *
          (PowerSeries.C Polynomial.X * PowerSeries.C wInvS)) := by
    rw [hrpdef, hmul, PowerSeries.derivative_C, hDL]
    simp
  have hDexp : PowerSeries.derivative
        (PowerSeries.subst rootPhase (PowerSeries.exp (Polynomial R))) =
      PowerSeries.subst rootPhase (PowerSeries.exp (Polynomial R)) *
        PowerSeries.derivative rootPhase := by
    rw [PowerSeries.derivative_subst hrootSubst, PowerSeries.derivative_exp]
  have hNF : weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) z =
      PowerSeries.subst rootPhase (PowerSeries.exp (Polynomial R)) *
        PowerSeries.subst y (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ)) *
          PowerSeries.subst σ bernoulliStirlingStationaryExpansion := by
    have hNF0 := weightedStationaryNormalFactor_unit_eq (R := Polynomial R) w Polynomial.X z
    dsimp only at hNF0
    rw [← hwInvdef, ← hzInvdef, ← haInvdef, ← hydef, ← hσdef, ← hLQdef, ← hrpdef] at hNF0
    exact hNF0
  rw [hNF, hmul, hmul, hDexp, hDroot, hDBin, hBin', hDStir, hStir', hDσ]
  ring

end HodgeAtoms
