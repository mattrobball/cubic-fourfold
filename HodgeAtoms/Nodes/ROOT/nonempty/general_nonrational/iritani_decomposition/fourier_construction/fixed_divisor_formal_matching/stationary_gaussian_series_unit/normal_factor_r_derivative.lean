module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.log_remainder
public import HodgeAtoms.Nodes.«def».coeffwise_inner_derivative.api
import TauCeti.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- The coefficientwise derivative of the one-root normal factor at the formal root
`Polynomial.X`, when the unit `z` is constant in the root variable: the normal factor
times the sum of the logarithmic derivatives of its three factors. -/
@[blueprint "stationary_gaussian_series_unit.normal_factor_r_derivative"]
theorem weightedStationaryNormalFactor_coeffwise_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (w : ℚˣ) (z : (Polynomial R)ˣ)
    (hz : Polynomial.derivative ((z : Polynomial R)) = 0)
    (hzinv : Polynomial.derivative ((((z⁻¹ : (Polynomial R)ˣ) : Polynomial R))) = 0) :
    coeffwiseUDerivative
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) z) =
      weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) z *
        (PowerSeries.C (-(((z⁻¹ : (Polynomial R)ˣ) : Polynomial R))) * PowerSeries.subst (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X)) (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) +
          PowerSeries.C (-Polynomial.X * (((z⁻¹ : (Polynomial R)ˣ) : Polynomial R))) *
            PowerSeries.subst (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X)) (PowerSeries.derivative (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)))) * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X) +
          PowerSeries.C (algebraMap ℚ (Polynomial R) (-1 / 2)) *
            PowerSeries.invOfUnit (1 + (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) 1 * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X) +
          (-PowerSeries.subst (PowerSeries.C (z : Polynomial R) * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X) * PowerSeries.invOfUnit (1 + (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) 1) (PowerSeries.derivative bernoulliCorrectionSeries)) *
            (-((PowerSeries.C (z : Polynomial R) * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X) * PowerSeries.invOfUnit (1 + (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) 1) * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X) * PowerSeries.invOfUnit (1 + (PowerSeries.C Polynomial.X * (PowerSeries.C (algebraMap ℚ (Polynomial R) (((w⁻¹ : ℚˣ) : ℚ))) * PowerSeries.X))) 1))) := by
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
  have hderiv_alg : ∀ q : ℚ, Polynomial.derivative (algebraMap ℚ (Polynomial R) q) = 0 := by
    intro q
    have hq : algebraMap ℚ (Polynomial R) q = Polynomial.C (algebraMap ℚ R q) := by
      rw [IsScalarTower.algebraMap_apply ℚ R (Polynomial R), Polynomial.algebraMap_apply,
        Algebra.algebraMap_self_apply]
    rw [hq, Polynomial.derivative_C]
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
  have hs_zeroS : ∀ (q : PowerSeries (Polynomial R)) (hq : PowerSeries.HasSubst q),
      PowerSeries.subst q (0 : PowerSeries (Polynomial R)) = 0 := by
    intro q hq
    rw [← PowerSeries.coe_substAlgHom hq, map_zero]
  have hs_zeroQ : ∀ (q : PowerSeries (Polynomial R)) (hq : PowerSeries.HasSubst q),
      PowerSeries.subst q (0 : PowerSeries ℚ) = 0 := by
    intro q hq
    rw [← PowerSeries.coe_substAlgHom hq, map_zero]
  have hD1 : coeffwiseUDerivative (1 : PowerSeries (Polynomial R)) = 0 := by
    rw [show (1 : PowerSeries (Polynomial R)) = PowerSeries.C 1 from by simp,
      coeffwiseUDerivative_C]
    simp
  have hwInv0 : Polynomial.derivative wInvS = 0 := by
    rw [hwInvdef]
    exact hderiv_alg _
  have hDaInv : coeffwiseUDerivative aInv = 0 := by
    rw [haInvdef, coeffwiseUDerivative_mul, coeffwiseUDerivative_C, hwInv0,
      coeffwiseUDerivative_X]
    simp
  have hDy : coeffwiseUDerivative y = aInv := by
    rw [hydef, coeffwiseUDerivative_mul, coeffwiseUDerivative_C, hDaInv]
    simp
  have hinv_mul : PowerSeries.invOfUnit (1 + y) 1 * (1 + y) = 1 :=
    PowerSeries.invOfUnit_mul _ _ (by simp [h1y1])
  have hinv_mul' : (1 + y) * PowerSeries.invOfUnit (1 + y) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp [h1y1])
  have hDinv : coeffwiseUDerivative (PowerSeries.invOfUnit (1 + y) 1) =
      -PowerSeries.invOfUnit (1 + y) 1 * aInv * PowerSeries.invOfUnit (1 + y) 1 := by
    have hprod : coeffwiseUDerivative ((1 + y) * PowerSeries.invOfUnit (1 + y) 1) = 0 := by
      rw [hinv_mul', hD1]
    rw [coeffwiseUDerivative_mul, coeffwiseUDerivative_add, hDy, hD1] at hprod
    simp only [zero_add] at hprod
    linear_combination (PowerSeries.invOfUnit (1 + y) 1) * hprod -
      (coeffwiseUDerivative (PowerSeries.invOfUnit (1 + y) 1)) * hinv_mul
  have hDz : coeffwiseUDerivative (PowerSeries.C (z : Polynomial R)) = 0 := by
    rw [coeffwiseUDerivative_C, hz]
    simp
  have hDσ : coeffwiseUDerivative σ =
      -(σ * aInv * PowerSeries.invOfUnit (1 + y) 1) := by
    rw [hσdef, coeffwiseUDerivative_mul, coeffwiseUDerivative_mul, hDz, hDaInv, hDinv]
    simp only [zero_mul, mul_zero, add_zero, zero_add]
    ring
  have hzero_chain : ∀ (F : PowerSeries ℚ) (q : PowerSeries (Polynomial R))
      (hq : PowerSeries.HasSubst q),
      coeffwiseUDerivative (PowerSeries.subst q F) =
        PowerSeries.subst q (PowerSeries.derivative F) * coeffwiseUDerivative q := by
    intro F q hq
    have h := coeffwiseDeriv_subst_aux (fun _ => (0 : PowerSeries ℚ)) coeffwiseUDerivative
      (fun _ => 0) Polynomial.derivative
      (by intro F G; simp) (by intro F G; simp) (by intro F j; simp)
      (by intro c; simp) (by intro d; simp)
      coeffwiseUDerivative_add coeffwiseUDerivative_mul coeffwiseUDerivative_coeff
      (by intro c; simp only [PowerSeries.algebraMap_apply, coeffwiseUDerivative_C, hderiv_alg,
        map_zero]) F q hq
    simp only [hs_zeroQ q hq, zero_add] at h
    exact h
  have hDL : coeffwiseUDerivative (PowerSeries.subst y LQ) =
      PowerSeries.subst y (PowerSeries.derivative LQ) * aInv := by
    rw [hzero_chain LQ y hySubst, hDy]
  have hDStir : coeffwiseUDerivative (PowerSeries.subst σ bernoulliStirlingStationaryExpansion) =
      PowerSeries.subst σ (PowerSeries.derivative bernoulliStirlingStationaryExpansion) *
        coeffwiseUDerivative σ := hzero_chain _ _ hσSubst
  have hDBin0 : coeffwiseUDerivative
      (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ)) = 0 := by
    refine PowerSeries.ext fun j => ?_
    rw [coeffwiseUDerivative_coeff, PowerSeries.binomialSeries_coeff, Algebra.smul_def, mul_one,
      hderiv_alg]
    simp
  have hDBin : coeffwiseUDerivative
        (PowerSeries.subst y (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ))) =
      PowerSeries.subst y (PowerSeries.derivative
        (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ))) * aInv := by
    rw [coeffwiseUDerivative_subst_chain _ _ hySubst, hDBin0, hs_zeroS y hySubst, hDy]
    simp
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
  have hStir' : PowerSeries.subst σ (PowerSeries.derivative
        bernoulliStirlingStationaryExpansion) =
      -PowerSeries.subst σ bernoulliStirlingStationaryExpansion *
        PowerSeries.subst σ (PowerSeries.derivative bernoulliCorrectionSeries) := by
    rw [derivative_bernoulliStirlingStationaryExpansion,
      ← PowerSeries.coe_substAlgHom hσSubst, map_mul, map_neg,
      PowerSeries.coe_substAlgHom]
  have hDC : coeffwiseUDerivative (PowerSeries.C (-Polynomial.X * zInv)) =
      PowerSeries.C (-zInv) := by
    rw [coeffwiseUDerivative_C]
    congr 1
    simp [Polynomial.derivative_mul, hzinv]
  have hDroot : coeffwiseUDerivative rootPhase =
      PowerSeries.C (-zInv) * PowerSeries.subst y LQ +
        PowerSeries.C (-Polynomial.X * zInv) *
          (PowerSeries.subst y (PowerSeries.derivative LQ) * aInv) := by
    rw [hrpdef, coeffwiseUDerivative_mul, hDC, hDL]
  have hDexp : coeffwiseUDerivative
        (PowerSeries.subst rootPhase (PowerSeries.exp (Polynomial R))) =
      PowerSeries.subst rootPhase (PowerSeries.exp (Polynomial R)) *
        coeffwiseUDerivative rootPhase := by
    rw [coeffwiseUDerivative_subst_exp rootPhase hroot0, mul_comm]
  have hNF : weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) z =
      PowerSeries.subst rootPhase (PowerSeries.exp (Polynomial R)) *
        PowerSeries.subst y (PowerSeries.binomialSeries (Polynomial R) (-1 / 2 : ℚ)) *
          PowerSeries.subst σ bernoulliStirlingStationaryExpansion := by
    have hNF0 := weightedStationaryNormalFactor_unit_eq (R := Polynomial R) w Polynomial.X z
    dsimp only at hNF0
    rw [← hwInvdef, ← hzInvdef, ← haInvdef, ← hydef, ← hσdef, ← hLQdef, ← hrpdef] at hNF0
    exact hNF0
  rw [hNF, coeffwiseUDerivative_mul, coeffwiseUDerivative_mul, hDexp, hDroot, hDBin, hBin',
    hDStir, hStir', hDσ]
  ring

end HodgeAtoms
