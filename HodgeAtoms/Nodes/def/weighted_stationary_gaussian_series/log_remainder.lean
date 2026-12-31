module

public import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.bernoulli_correction_series.api
public import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section

namespace HodgeAtoms

theorem logRemainder_add_X_mul_derivative :
    (PowerSeries.mk fun k : ℕ =>
        if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) +
      PowerSeries.X * PowerSeries.derivative
        (PowerSeries.mk fun k : ℕ =>
          if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) =
      PowerSeries.log ℚ := by
  have hcoeff : ∀ k : ℕ, PowerSeries.coeff k
      (PowerSeries.mk fun k : ℕ =>
        if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) =
      if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)) := by
    intro k
    rw [PowerSeries.coeff_mk]
  ext n
  rcases n with _ | m
  · simp [hcoeff]
  · have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
    rw [map_add, hcoeff, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hcoeff,
      PowerSeries.coeff_log]
    simp only [show ¬ (m + 1 = 0) by omega, if_false, Algebra.algebraMap_self,
      RingHom.id_apply]
    push_cast
    field_simp
    ring

theorem one_add_X_mul_log_sub_X :
    (1 + PowerSeries.X) * PowerSeries.log ℚ - PowerSeries.X =
      PowerSeries.X * (PowerSeries.mk fun k : ℕ =>
        if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) := by
  have hcoeff : ∀ k : ℕ, PowerSeries.coeff k
      (PowerSeries.mk fun k : ℕ =>
        if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) =
      if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)) := by
    intro k
    rw [PowerSeries.coeff_mk]
  ext n
  rcases n with _ | _ | m
  · simp [hcoeff]
  · rw [show (1 + PowerSeries.X) * PowerSeries.log ℚ - PowerSeries.X =
        PowerSeries.log ℚ + PowerSeries.X * PowerSeries.log ℚ - PowerSeries.X from by ring]
    simp [hcoeff]
  · have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
    have e1 : (-1 : ℚ) ^ (m + 2 + 1) = -(-1 : ℚ) ^ (m + 2) := by
      rw [pow_succ]
      ring
    have hcoeff1 : PowerSeries.coeff (m + 2)
          ((1 + PowerSeries.X) * PowerSeries.log ℚ - PowerSeries.X) =
        PowerSeries.coeff (m + 2) (PowerSeries.log ℚ) +
          PowerSeries.coeff (m + 1) (PowerSeries.log ℚ) := by
      rw [show (1 + PowerSeries.X) * PowerSeries.log ℚ - PowerSeries.X =
        PowerSeries.log ℚ + PowerSeries.X * PowerSeries.log ℚ - PowerSeries.X from by ring]
      simp only [map_sub, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X,
        show ¬ (m + 2 = 1) by omega, if_false, if_true, sub_zero, add_zero]
    rw [hcoeff1, PowerSeries.coeff_succ_X_mul]
    simp only [PowerSeries.coeff_log, hcoeff]
    simp only [show ¬ (m + 2 = 0) by omega, show ¬ (m + 1 = 0) by omega,
      if_false, Algebra.algebraMap_self, RingHom.id_apply]
    rw [e1]
    push_cast
    field_simp
    ring

theorem subst_map_algebraMap {S : Type*} [CommRing S] [Algebra ℚ S]
    (F : PowerSeries ℚ) (q : PowerSeries S) (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst q F = PowerSeries.subst q (PowerSeries.map (algebraMap ℚ S) F) := by
  have h1 : (PowerSeries.substAlgHom hq) F =
      PowerSeries.subst q (PowerSeries.map (algebraMap ℚ S) F) := by
    simp only [PowerSeries.substAlgHom,
      MvPowerSeries.substAlgHom_apply_eq_subst_map hq.const, PowerSeries.subst_def]
    rfl
  rwa [PowerSeries.coe_substAlgHom hq] at h1

theorem subst_log_logOf {S : Type*} [CommRing S] [Algebra ℚ S]
    (q : PowerSeries S) (hq : PowerSeries.constantCoeff q = 0) :
    PowerSeries.subst q (PowerSeries.log ℚ) = (1 + q).logOf := by
  rw [subst_map_algebraMap _ _ (PowerSeries.HasSubst.of_constantCoeff_zero hq),
    PowerSeries.map_log, PowerSeries.logOf_eq]
  congr 1
  simp

theorem derivative_bernoulliStirlingStationaryExpansion :
    PowerSeries.derivative bernoulliStirlingStationaryExpansion =
      -bernoulliStirlingStationaryExpansion *
        PowerSeries.derivative bernoulliCorrectionSeries := by
  have hg : PowerSeries.HasSubst (-bernoulliCorrectionSeries) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      simp only [map_neg]
      exact neg_eq_zero.mpr bernoulliCorrectionSeries_constantCoeff)
  rw [bernoulliStirlingStationaryExpansion_eq, PowerSeries.derivative_subst hg,
    PowerSeries.derivative_exp, map_neg]
  ring

end HodgeAtoms
