module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.change.«5ad1f60579156e9a7181579cChild1»
import HodgeAtoms.Nodes.change.«5ad1f60579156e9a7181579cChild2»
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Binomial
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.MvPowerSeries.Substitution
import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.bernoulli_correction_series.api
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

public section

namespace HodgeAtoms

/-- The normal-factor shift: the one-root normal factor at `ρ`, times `w + ρ u`, is
`w` times the normal factor at `ρ - z`. -/
@[blueprint "stationary_gaussian_series_unit.normal_factor_shift"]
theorem weightedStationaryNormalFactor_rootShift {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) :
    weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z *
        (PowerSeries.C (algebraMap ℚ R (w : ℚ)) + PowerSeries.C ρ * PowerSeries.X) =
      PowerSeries.C (algebraMap ℚ R (w : ℚ)) *
        weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ - (z : R)) z := by
  classical
  set wR : R := algebraMap ℚ R (w : ℚ) with hwRdef
  set wInvR : R := algebraMap ℚ R (((w⁻¹ : ℚˣ) : ℚ)) with hwInvRdef
  have hw1 : wR * wInvR = 1 := by
    rw [hwRdef, hwInvRdef, ← map_mul]
    have hval : (w : ℚ) * (((w⁻¹ : ℚˣ) : ℚ)) = 1 := by
      exact_mod_cast Units.mul_inv w
    rw [hval, map_one]
  set zR : R := (z : R) with hzRdef
  set zInvR : R := (((z⁻¹ : Rˣ) : R)) with hzInvRdef
  have hz1 : zR * zInvR = 1 := by
    rw [hzRdef, hzInvRdef]
    exact_mod_cast Units.mul_inv z
  set a : PowerSeries R := PowerSeries.C wInvR * PowerSeries.X with hadef
  set y : PowerSeries R := PowerSeries.C ρ * a with hydef
  set y' : PowerSeries R := PowerSeries.C (ρ - zR) * a with hy'def
  set t : PowerSeries R := PowerSeries.C zR * a with htdef
  set s : PowerSeries R := t * PowerSeries.invOfUnit (1 + y) 1 with hsdef
  set s' : PowerSeries R := t * PowerSeries.invOfUnit (1 + y') 1 with hs'def
  have ha0 : PowerSeries.constantCoeff a = 0 := by simp [hadef]
  have hy0 : PowerSeries.constantCoeff y = 0 := by simp [hydef, ha0]
  have hy'0 : PowerSeries.constantCoeff y' = 0 := by simp [hy'def, ha0]
  have ht0 : PowerSeries.constantCoeff t = 0 := by simp [htdef, ha0]
  have hs0 : PowerSeries.constantCoeff s = 0 := by simp [hsdef, ht0]
  have hs'0 : PowerSeries.constantCoeff s' = 0 := by simp [hs'def, ht0]
  have h1y1 : PowerSeries.constantCoeff (1 + y) = 1 := by simp [hy0]
  have h1y'1 : PowerSeries.constantCoeff (1 + y') = 1 := by simp [hy'0]
  have h1s1 : PowerSeries.constantCoeff (1 - s) = 1 := by simp [hs0]
  have hySubst : PowerSeries.HasSubst y :=
    PowerSeries.HasSubst.of_constantCoeff_zero hy0
  have hy'Subst : PowerSeries.HasSubst y' :=
    PowerSeries.HasSubst.of_constantCoeff_zero hy'0
  have hsSubst : PowerSeries.HasSubst s :=
    PowerSeries.HasSubst.of_constantCoeff_zero hs0
  have hs'Subst : PowerSeries.HasSubst s' :=
    PowerSeries.HasSubst.of_constantCoeff_zero hs'0
  have hyy' : y = y' + t := by
    rw [hydef, hy'def, htdef, map_sub]
    ring
  have hs_mul : s * (1 + y) = t := by
    rw [hsdef, mul_assoc, PowerSeries.invOfUnit_mul _ _ (by simp [h1y1]), mul_one]
  have hs'_mul : s' * (1 + y') = t := by
    rw [hs'def, mul_assoc, PowerSeries.invOfUnit_mul _ _ (by simp [h1y'1]), mul_one]
  have hs_mul' : (1 + y) * s = t := by rw [mul_comm]; exact hs_mul
  have h1y'eq : 1 + y' = (1 + y) * (1 - s) := by
    have hstep : (1 + y) * (1 - s) = 1 + y - t := by
      rw [mul_sub, mul_one, hs_mul']
    rw [hstep]
    have hy't : y' = y - t := by rw [hyy', add_sub_cancel_right]
    rw [hy't]
    ring
  have hlog' : (1 + y').logOf = (1 + y).logOf + (1 - s).logOf := by
    rw [h1y'eq]
    exact PowerSeries.logOf_mul h1y1 h1s1
  have hcross : ∀ (F : PowerSeries ℚ) (q : PowerSeries R), PowerSeries.HasSubst q →
      PowerSeries.subst q F =
        PowerSeries.subst q (PowerSeries.map (algebraMap ℚ R) F) := by
    intro F q hq
    have h1 : (PowerSeries.substAlgHom hq) F =
        PowerSeries.subst q (PowerSeries.map (algebraMap ℚ R) F) := by
      simp only [PowerSeries.substAlgHom,
        MvPowerSeries.substAlgHom_apply_eq_subst_map hq.const, PowerSeries.subst_def]
      rfl
    rwa [PowerSeries.coe_substAlgHom hq] at h1
  have hlog_id : ∀ q : PowerSeries R, PowerSeries.constantCoeff q = 0 →
      PowerSeries.subst q (PowerSeries.log ℚ) = (1 + q).logOf := by
    intro q hq0
    rw [hcross _ _ (PowerSeries.HasSubst.of_constantCoeff_zero hq0), PowerSeries.map_log,
      PowerSeries.logOf_eq]
    congr 1
    simp
  have hconst_logOf : ∀ q : PowerSeries R, PowerSeries.constantCoeff q = 0 →
      MvPowerSeries.constantCoeff (1 + q).logOf = 0 := by
    intro q hq
    rw [← hlog_id q hq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hq]
    simp [show PowerSeries.constantCoeff (PowerSeries.log ℚ) = 0 from by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_log]
      simp]
  have hsmulC : ∀ (c : ℚ) (F : PowerSeries R),
      c • F = PowerSeries.C (algebraMap ℚ R c) * F := by
    intro c F
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply]
  set LQ : PowerSeries ℚ := PowerSeries.mk fun k : ℕ =>
    if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)) with hLQdef
  have hLQcoeff : ∀ k : ℕ, PowerSeries.coeff k LQ =
      if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)) := by
    intro k
    rw [hLQdef, PowerSeries.coeff_mk]
  have hLQ0 : PowerSeries.constantCoeff LQ = 0 := by simp [hLQdef]
  set DQ : PowerSeries ℚ := PowerSeries.mk fun n : ℕ =>
    if n = 0 then (0 : ℚ) else ((n - 1 : ℚ) / (2 * n * (n + 1))) with hDQdef
  have hDQcoeff : ∀ n : ℕ, PowerSeries.coeff n DQ =
      if n = 0 then (0 : ℚ) else ((n - 1 : ℚ) / (2 * n * (n + 1))) := by
    intro n
    rw [hDQdef, PowerSeries.coeff_mk]
  set gQ : PowerSeries ℚ := PowerSeries.mk fun n : ℕ =>
    if n = 0 then (0 : ℚ) else (1 : ℚ) with hgQdef
  have hgQ0 : PowerSeries.constantCoeff gQ = 0 := by simp [hgQdef]
  have hgSubst : PowerSeries.HasSubst gQ :=
    PowerSeries.HasSubst.of_constantCoeff_zero hgQ0
  have hU1 : (1 + PowerSeries.X) * PowerSeries.log ℚ - PowerSeries.X =
      PowerSeries.X * LQ := by
    ext n
    rcases n with _ | _ | m
    · simp [hLQcoeff]
    · rw [show (1 + PowerSeries.X) * PowerSeries.log ℚ - PowerSeries.X =
        PowerSeries.log ℚ + PowerSeries.X * PowerSeries.log ℚ - PowerSeries.X from by ring]
      simp [hLQcoeff]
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
      simp only [PowerSeries.coeff_log, hLQcoeff]
      simp only [show ¬ (m + 2 = 0) by omega, show ¬ (m + 1 = 0) by omega,
        if_false, Algebra.algebraMap_self, RingHom.id_apply]
      rw [e1]
      push_cast
      field_simp
      ring
  set MminusQ : PowerSeries ℚ := PowerSeries.subst (-PowerSeries.X) (PowerSeries.log ℚ)
    with hMdef
  have hMcoeff : ∀ n : ℕ, PowerSeries.coeff n MminusQ =
      if n = 0 then (0 : ℚ) else -1 / (n : ℚ) := by
    intro n
    have hMrescale : MminusQ = PowerSeries.rescale (-1) (PowerSeries.log ℚ) := by
      rw [hMdef, PowerSeries.rescale_eq_subst]
      congr 1
      simp
    rw [hMrescale, PowerSeries.coeff_rescale, PowerSeries.coeff_log]
    by_cases hn : n = 0
    · simp [hn]
    · have hsign2 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + 1) = -1 := by
        have h1 : (-1 : ℚ) ^ (n + 1) = -((-1 : ℚ) ^ n) := by
          rw [pow_succ]
          ring
        have h2 : ((-1 : ℚ) ^ n) ^ 2 = 1 := by
          rw [← pow_mul, show n * 2 = 2 * n by ring, pow_mul]
          simp
        calc (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + 1) = -(((-1 : ℚ) ^ n) ^ 2) := by
              rw [h1, pow_two]
              ring
          _ = -1 := by rw [h2]
      simp only [hn, if_false, Algebra.algebraMap_self, RingHom.id_apply]
      calc (-1 : ℚ) ^ n * ((-1 : ℚ) ^ (n + 1) / (n : ℚ))
          = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + 1)) / (n : ℚ) := by ring
        _ = -1 / (n : ℚ) := by rw [hsign2]
  have hM0 : PowerSeries.constantCoeff MminusQ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hMcoeff]
    simp
  have hU2 : PowerSeries.X * DQ + PowerSeries.X =
      -((1 - PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) * MminusQ) := by
    ext n
    rcases n with _ | _ | m
    · simp [hM0, hDQcoeff]
    · rw [show (1 - PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) * MminusQ =
        MminusQ - PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.X * MminusQ) from by ring]
      simp [hMcoeff, hDQcoeff]
    · have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
      have hcoeffL : PowerSeries.coeff (m + 2) (PowerSeries.X * DQ + PowerSeries.X) =
          PowerSeries.coeff (m + 1) DQ := by
        simp only [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X,
          show ¬ (m + 2 = 1) by omega, if_false, add_zero]
      have hcoeffR : PowerSeries.coeff (m + 2)
            (-((1 - PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) * MminusQ)) =
          -(PowerSeries.coeff (m + 2) MminusQ -
            (1 / 2 : ℚ) * PowerSeries.coeff (m + 1) MminusQ) := by
        rw [show (1 - PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) * MminusQ =
          MminusQ - PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.X * MminusQ) from by ring]
        simp only [map_neg, map_sub, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul]
      rw [hcoeffL, hcoeffR, hDQcoeff, hMcoeff, hMcoeff]
      simp only [show ¬ (m + 2 = 0) by omega, show ¬ (m + 1 = 0) by omega,
        if_false]
      push_cast
      field_simp
      ring
  have hU1_gen : ∀ r : R,
      (1 + PowerSeries.C r * a) * (1 + PowerSeries.C r * a).logOf -
        (PowerSeries.C r * a) =
      (PowerSeries.C r * a) * PowerSeries.subst (PowerSeries.C r * a) LQ := by
    intro r
    have hq0 : PowerSeries.constantCoeff (PowerSeries.C r * a) = 0 := by simp [ha0]
    have hqSubst : PowerSeries.HasSubst (PowerSeries.C r * a) :=
      PowerSeries.HasSubst.of_constantCoeff_zero hq0
    have hsub := congrArg (PowerSeries.substAlgHom hqSubst) hU1
    simp only [map_sub, map_mul, map_add, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at hsub
    rwa [hlog_id _ hq0] at hsub
  have hMsubsts : PowerSeries.subst s MminusQ = (1 - s).logOf := by
    rw [hMdef, PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero (show
        PowerSeries.constantCoeff (-PowerSeries.X : PowerSeries ℚ) = 0 by simp)) hsSubst]
    have hnegX : PowerSeries.subst s (-PowerSeries.X : PowerSeries ℚ) = -s := by
      rw [← PowerSeries.coe_substAlgHom hsSubst, map_neg, PowerSeries.substAlgHom_X]
    rw [hnegX, hlog_id (-s) (by simp [hs0])]
    congr 1
    ring
  have hU2s : s * PowerSeries.subst s DQ + s =
      -(1 - PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * s) * (1 - s).logOf := by
    have hsub := congrArg (PowerSeries.substAlgHom hsSubst) hU2
    simp only [map_add, map_mul, map_neg, map_sub, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at hsub
    rw [hMsubsts] at hsub
    have hCsubst : PowerSeries.subst s (PowerSeries.C (1 / 2 : ℚ)) =
        PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) := by
      rw [hcross _ _ hsSubst, PowerSeries.map_C]
      exact PowerSeries.subst_C _
    rw [hCsubst] at hsub
    rw [neg_mul]
    exact hsub
  have hgQeq : (1 - PowerSeries.X) * gQ = PowerSeries.X := by
    have hgQcoeff : ∀ k : ℕ, PowerSeries.coeff k gQ =
        if k = 0 then (0 : ℚ) else (1 : ℚ) := by
      intro k
      rw [hgQdef, PowerSeries.coeff_mk]
    ext n
    rcases n with _ | _ | m
    · simp [hgQcoeff, hgQ0]
    · rw [show (1 - PowerSeries.X) * gQ = gQ - PowerSeries.X * gQ from by ring]
      simp [hgQcoeff]
    · rw [show (1 - PowerSeries.X) * gQ = gQ - PowerSeries.X * gQ from by ring]
      simp only [map_sub, hgQcoeff, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X,
        show ¬ (m + 2 = 0) by omega, show ¬ (m + 2 = 1) by omega,
        show ¬ (m + 1 = 0) by omega, if_false, sub_self]
  have hs'_eq : s' = PowerSeries.subst s gQ := by
    have hunit1s : IsUnit (1 - s : PowerSeries R) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [h1s1])
    apply hunit1s.mul_left_cancel
    have hleft : (1 - s) * s' = s := by
      have hunit1y : IsUnit (1 + y : PowerSeries R) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [h1y1])
      apply hunit1y.mul_right_cancel
      calc ((1 - s) * s') * (1 + y) = s' * ((1 - s) * (1 + y)) := by ring
        _ = s' * (1 + y') := by rw [mul_comm (1 - s) (1 + y), ← h1y'eq]
        _ = t := hs'_mul
        _ = s * (1 + y) := hs_mul.symm
    have hright : (1 - s) * PowerSeries.subst s gQ = s := by
      have hsub := congrArg (PowerSeries.substAlgHom hsSubst) hgQeq
      simp only [map_mul, map_sub, map_one, PowerSeries.substAlgHom_X,
        PowerSeries.coe_substAlgHom] at hsub
      exact hsub
    rw [hleft, hright]
  have hBdiff : PowerSeries.subst s' bernoulliCorrectionSeries -
        PowerSeries.subst s bernoulliCorrectionSeries =
      PowerSeries.subst s DQ := by
    have hDQeq : (PowerSeries.mk fun n : ℕ =>
        if n < 2 then (0 : ℚ) else ((n - 1 : ℚ) / (2 * n * (n + 1)))) = DQ := by
      ext n
      rw [hDQdef, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases n with _ | _ | m
      · simp
      · simp
      · simp
    have hsub := congrArg (PowerSeries.substAlgHom hsSubst)
      bernoulliCorrectionSeriesUnitShiftDifference
    simp only [map_sub, PowerSeries.coe_substAlgHom] at hsub
    rw [PowerSeries.subst_comp_subst_apply hgSubst hsSubst, ← hs'_eq, hDQeq] at hsub
    exact hsub
  have hSform : ∀ q : PowerSeries R, PowerSeries.constantCoeff q = 0 →
      PowerSeries.subst q bernoulliStirlingStationaryExpansion =
        PowerSeries.subst (-PowerSeries.subst q bernoulliCorrectionSeries)
          (PowerSeries.exp R) := by
    intro q hq0
    have hqSubst : PowerSeries.HasSubst q :=
      PowerSeries.HasSubst.of_constantCoeff_zero hq0
    have hnegq0 : PowerSeries.constantCoeff
        (-PowerSeries.subst q bernoulliCorrectionSeries) = 0 := by
      have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hq0
        bernoulliCorrectionSeries
      rw [bernoulliCorrectionSeries_constantCoeff, map_zero] at h
      rw [map_neg]
      show -MvPowerSeries.constantCoeff (PowerSeries.subst q bernoulliCorrectionSeries) = 0
      rw [h, neg_zero]
    rw [bernoulliStirlingStationaryExpansion_eq,
      PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero (show
          PowerSeries.constantCoeff (-bernoulliCorrectionSeries) = 0 by
          simp [bernoulliCorrectionSeries_constantCoeff])) hqSubst]
    have hneg : PowerSeries.subst q (-bernoulliCorrectionSeries) =
        -PowerSeries.subst q bernoulliCorrectionSeries := by
      rw [← PowerSeries.coe_substAlgHom hqSubst, map_neg, PowerSeries.coe_substAlgHom]
    rw [hneg, hcross _ _ (PowerSeries.HasSubst.of_constantCoeff_zero hnegq0),
      PowerSeries.map_exp]
  have hHform : ∀ q : PowerSeries R, PowerSeries.constantCoeff q = 0 →
      PowerSeries.subst q (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) =
        PowerSeries.subst (PowerSeries.C (algebraMap ℚ R (-1 / 2 : ℚ)) * (1 + q).logOf)
          (PowerSeries.exp R) := by
    intro q hq0
    have h1q : PowerSeries.constantCoeff (1 + q) = 1 := by simp [hq0]
    have hqeq : PowerSeries.subst q (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) =
        (1 + q).binomialPow (-1 / 2 : ℚ) := by
      rw [PowerSeries.binomialPow_def]
      congr 1
      simp
    rw [hqeq, ← PowerSeries.subst_exp_smul_logOf h1q, hsmulC]
  have hscalar : ∀ r : R, t * PowerSeries.C (-r * zInvR) = -(PowerSeries.C r * a) := by
    intro r
    have hzz : zR * (-r * zInvR) = -r := by linear_combination (-r) * hz1
    calc t * PowerSeries.C (-r * zInvR) =
          (PowerSeries.C zR * PowerSeries.C (-r * zInvR)) * a := by
          rw [htdef]
          ring
      _ = PowerSeries.C (-r) * a := by rw [← map_mul, hzz]
      _ = -(PowerSeries.C r * a) := by rw [map_neg, neg_mul]
  have hph_gen : ∀ r : R, t * (PowerSeries.C (-r * zInvR) *
        PowerSeries.subst (PowerSeries.C r * a) LQ) =
      (PowerSeries.C r * a) - (1 + PowerSeries.C r * a) * (1 + PowerSeries.C r * a).logOf := by
    intro r
    rw [← mul_assoc, hscalar]
    linear_combination hU1_gen r
  have hph : t * (PowerSeries.C (-ρ * zInvR) * PowerSeries.subst y LQ) =
      y - (1 + y) * (1 + y).logOf := hph_gen ρ
  have hph' : t * (PowerSeries.C (-(ρ - zR) * zInvR) * PowerSeries.subst y' LQ) =
      y' - (1 + y') * (1 + y').logOf := hph_gen (ρ - zR)
  have hD_t : t * PowerSeries.subst s DQ =
      (1 + y) * (-s - (1 - PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * s) *
        (1 - s).logOf) := by
    have hsD : s * PowerSeries.subst s DQ =
        -s - (1 - PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * s) * (1 - s).logOf := by
      linear_combination hU2s
    rw [← hs_mul', mul_assoc, hsD]
  have hsexpdiff_t : t * (-PowerSeries.subst s' bernoulliCorrectionSeries) =
      t * (-PowerSeries.subst s bernoulliCorrectionSeries) -
        t * PowerSeries.subst s DQ := by
    linear_combination -t * hBdiff
  have hCneg : PowerSeries.C (algebraMap ℚ R (-1 / 2 : ℚ)) =
      -PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) := by
    simp only [show (-1 / 2 : ℚ) = -(1 / 2 : ℚ) by norm_num, map_neg]
  have h2c : (2 : PowerSeries R) * PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) = 1 := by
    have h2R : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
      rw [show (2 : R) = algebraMap ℚ R 2 from (map_ofNat (algebraMap ℚ R) 2).symm,
        ← map_mul]
      norm_num
    have h2PS : (2 : PowerSeries R) = PowerSeries.C (2 : R) :=
      (map_ofNat PowerSeries.C 2).symm
    rw [h2PS, ← map_mul, h2R, map_one]
  have key : t * (PowerSeries.C (-(ρ - zR) * zInvR) * PowerSeries.subst y' LQ +
        PowerSeries.C (algebraMap ℚ R (-1 / 2 : ℚ)) * (1 + y').logOf +
        (-PowerSeries.subst s' bernoulliCorrectionSeries)) =
      t * ((1 + y).logOf + (PowerSeries.C (-ρ * zInvR) * PowerSeries.subst y LQ +
        PowerSeries.C (algebraMap ℚ R (-1 / 2 : ℚ)) * (1 + y).logOf +
        (-PowerSeries.subst s bernoulliCorrectionSeries))) := by
    simp only [mul_add]
    rw [hph', hph, hsexpdiff_t, hD_t, hlog']
    linear_combination ((1 + y).logOf + (1 - s).logOf - 1) * hyy' +
      (1 - PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (1 - s).logOf) * hs_mul' +
      ((1 - s).logOf * t) * hCneg + (-((1 - s).logOf * t)) * h2c
  have htX : t = PowerSeries.C (zR * wInvR) * PowerSeries.X := by
    rw [htdef, hadef, ← mul_assoc, ← map_mul]
  have hc_unit : IsUnit (zR * wInvR) :=
    (Units.isUnit z).mul ((Units.isUnit w⁻¹).map (algebraMap ℚ R))
  have ht_cancel : ∀ A B : PowerSeries R, t * A = t * B → A = B := by
    intro A B h
    ext n
    have hcoeff := congrArg (PowerSeries.coeff (n + 1)) h
    rw [htX] at hcoeff
    simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at hcoeff
    apply hc_unit.mul_left_cancel
    rw [mul_assoc, mul_assoc]
    exact hcoeff
  have hP'eq : (PowerSeries.C (-(ρ - zR) * zInvR) * PowerSeries.subst y' LQ +
        PowerSeries.C (algebraMap ℚ R (-1 / 2 : ℚ)) * (1 + y').logOf +
        (-PowerSeries.subst s' bernoulliCorrectionSeries)) =
      (1 + y).logOf + (PowerSeries.C (-ρ * zInvR) * PowerSeries.subst y LQ +
        PowerSeries.C (algebraMap ℚ R (-1 / 2 : ℚ)) * (1 + y).logOf +
        (-PowerSeries.subst s bernoulliCorrectionSeries)) :=
    ht_cancel _ _ key
  have hNFsum : weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z =
      PowerSeries.subst (PowerSeries.C (-ρ * zInvR) * PowerSeries.subst y LQ +
        PowerSeries.C (algebraMap ℚ R (-1 / 2 : ℚ)) * (1 + y).logOf +
        (-PowerSeries.subst s bernoulliCorrectionSeries)) (PowerSeries.exp R) := by
    have hNF := weightedStationaryNormalFactor_unit_eq (R := R) w ρ z
    dsimp only at hNF
    rw [← hzInvRdef, ← hzRdef, ← hwInvRdef, ← hadef, ← hydef, ← htdef, ← hsdef,
      ← hLQdef] at hNF
    rw [hNF, hHform y hy0, hSform s hs0]
    rw [← PowerSeries.subst_exp_add
      (PowerSeries.HasSubst.of_constantCoeff_zero (by
        simp [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hy0, hLQ0]))
      (PowerSeries.HasSubst.of_constantCoeff_zero (by
        simp only [map_mul,
          hconst_logOf y hy0,
          mul_zero]))]
    rw [← PowerSeries.subst_exp_add
      (PowerSeries.HasSubst.of_constantCoeff_zero (by
        simp only [map_add, map_mul,
          PowerSeries.constantCoeff_subst_of_constantCoeff_zero hy0, hLQ0, map_zero,
          mul_zero, zero_mul, add_zero,
          hconst_logOf y hy0]))
      (PowerSeries.HasSubst.of_constantCoeff_zero (by
        simp [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hs0,
          bernoulliCorrectionSeries_constantCoeff]))]
  have hNF'sum : weightedStationaryNormalFactor (fun _ : Unit => w)
        (fun _ => ρ - zR) z =
      PowerSeries.subst (PowerSeries.C (-(ρ - zR) * zInvR) *
          PowerSeries.subst y' LQ +
        PowerSeries.C (algebraMap ℚ R (-1 / 2 : ℚ)) * (1 + y').logOf +
        (-PowerSeries.subst s' bernoulliCorrectionSeries)) (PowerSeries.exp R) := by
    have hNF := weightedStationaryNormalFactor_unit_eq (R := R) w (ρ - zR) z
    dsimp only at hNF
    rw [← hzInvRdef, ← hzRdef, ← hwInvRdef, ← hadef, ← hy'def, ← htdef, ← hs'def,
      ← hLQdef] at hNF
    rw [hNF, hHform y' hy'0, hSform s' hs'0]
    rw [← PowerSeries.subst_exp_add
      (PowerSeries.HasSubst.of_constantCoeff_zero (by
        simp [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hy'0, hLQ0]))
      (PowerSeries.HasSubst.of_constantCoeff_zero (by
        simp only [map_mul,
          hconst_logOf y' hy'0,
          mul_zero]))]
    rw [← PowerSeries.subst_exp_add
      (PowerSeries.HasSubst.of_constantCoeff_zero (by
        simp only [map_add, map_mul,
          PowerSeries.constantCoeff_subst_of_constantCoeff_zero hy'0, hLQ0, map_zero,
          mul_zero, zero_mul, add_zero,
          hconst_logOf y' hy'0]))
      (PowerSeries.HasSubst.of_constantCoeff_zero (by
        simp [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hs'0,
          bernoulliCorrectionSeries_constantCoeff]))]
  have hNF'eq : weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ - zR) z =
      (1 + y) * weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z := by
    rw [hNF'sum, hP'eq, hNFsum,
      PowerSeries.subst_exp_add
        (PowerSeries.HasSubst.of_constantCoeff_zero
          (PowerSeries.constantCoeff_logOf h1y1))
        (PowerSeries.HasSubst.of_constantCoeff_zero (by
          simp only [map_add, map_mul, map_neg, neg_zero,
            PowerSeries.constantCoeff_subst_of_constantCoeff_zero hy0, hLQ0, map_zero,
            mul_zero, zero_mul, add_zero,
            hconst_logOf y hy0,
            PowerSeries.constantCoeff_subst_of_constantCoeff_zero hs0,
            bernoulliCorrectionSeries_constantCoeff])),
      PowerSeries.subst_exp_logOf h1y1]
  have hCwa : PowerSeries.C wR * a = PowerSeries.X := by
    rw [hadef, ← mul_assoc, ← map_mul, hw1]
    simp
  have hfactor : PowerSeries.C wR * (1 + y) =
      PowerSeries.C wR + PowerSeries.C ρ * PowerSeries.X := by
    calc PowerSeries.C wR * (1 + y) = PowerSeries.C wR + PowerSeries.C ρ * (PowerSeries.C wR * a) := by
          rw [hydef]
          ring
      _ = PowerSeries.C wR + PowerSeries.C ρ * PowerSeries.X := by rw [hCwa]
  rw [hzRdef] at hNF'eq
  rw [hNF'eq, ← hfactor]
  ring

end HodgeAtoms
