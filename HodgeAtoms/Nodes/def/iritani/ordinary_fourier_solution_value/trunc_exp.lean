module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.NatAntidiagonal

public section

open scoped BigOperators Classical

namespace HodgeAtoms

/-- For a power series `T` with zero constant term, multiplying a power series `s` on the left by
the truncated exponential `∑ (-T)^a / a!` is the sum over `a` of the coefficient of
`(-T)^a * s`. -/
theorem coeff_truncExpNeg_mul {A : Type*} [Ring A] [Algebra ℂ A]
    (T : PowerSeries A) (h0 : PowerSeries.coeff 0 T = 0)
    (s : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n
      ((PowerSeries.mk fun k => ∑ a ∈ Finset.range (k + 1),
        (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k ((-T) ^ a)) * s) =
    ∑ a ∈ Finset.range (n + 1),
      (a.factorial : ℂ)⁻¹ • PowerSeries.coeff n ((-T) ^ a * s) := by
  classical
  have hpow_zero : ∀ (S : PowerSeries A), PowerSeries.coeff 0 S = 0 →
      ∀ (a k : ℕ), k < a → PowerSeries.coeff k (S ^ a) = 0 := by
    intro S hS a
    induction a with
    | zero => intro k hk; omega
    | succ a ih =>
      intro k hk
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpadd : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hq : p.2 = 0
      · rw [hq, hS, mul_zero]
      · have hqpos : 0 < p.2 := Nat.pos_of_ne_zero hq
        have hplt : p.1 < a := by omega
        rw [ih p.1 hplt, zero_mul]
  have hz_neg : ∀ (a k : ℕ), k < a → PowerSeries.coeff k ((-T) ^ a) = 0 := by
    intro a k hk
    have hneg0 : PowerSeries.coeff 0 (-T) = 0 := by
      rw [map_neg, h0, neg_zero]
    exact hpow_zero (-T) hneg0 a k hk
  have hpow_extend : ∀ (p : ℕ), p ≤ n →
      (∑ a ∈ Finset.range (p + 1),
        (a.factorial : ℂ)⁻¹ • PowerSeries.coeff p ((-T) ^ a)) =
      ∑ a ∈ Finset.range (n + 1),
        (a.factorial : ℂ)⁻¹ • PowerSeries.coeff p ((-T) ^ a) := by
    intro p hp
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) ?_
    intro a ha ha_not
    rw [Finset.mem_range] at ha ha_not
    have hpa : p < a := by omega
    simp [hz_neg a p hpa]
  have hE (p : ℕ) (hp : p ≤ n) :
      PowerSeries.coeff p
        (PowerSeries.mk fun k => ∑ a ∈ Finset.range (k + 1),
          (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k ((-T) ^ a)) =
        ∑ a ∈ Finset.range (n + 1),
          (a.factorial : ℂ)⁻¹ • PowerSeries.coeff p ((-T) ^ a) := by
    rw [PowerSeries.coeff_mk]
    exact hpow_extend p hp
  rw [PowerSeries.coeff_mul]
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1
          (PowerSeries.mk fun k => ∑ a ∈ Finset.range (k + 1),
            (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k ((-T) ^ a)) *
          PowerSeries.coeff p.2 s)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (∑ a ∈ Finset.range (n + 1),
            (a.factorial : ℂ)⁻¹ • PowerSeries.coeff p.1 ((-T) ^ a)) *
            PowerSeries.coeff p.2 s := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hE p.1 (by have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          ∑ a ∈ Finset.range (n + 1),
            ((a.factorial : ℂ)⁻¹ • PowerSeries.coeff p.1 ((-T) ^ a)) *
              PowerSeries.coeff p.2 s := by
          simp only [Finset.sum_mul]
    _ = ∑ a ∈ Finset.range (n + 1),
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            ((a.factorial : ℂ)⁻¹ • PowerSeries.coeff p.1 ((-T) ^ a)) *
              PowerSeries.coeff p.2 s := by
          rw [Finset.sum_comm]
    _ = ∑ a ∈ Finset.range (n + 1),
          (a.factorial : ℂ)⁻¹ •
            PowerSeries.coeff n ((-T) ^ a * s) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [PowerSeries.coeff_mul]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          exact smul_mul_assoc ((a.factorial : ℂ)⁻¹)
            (PowerSeries.coeff p.1 ((-T) ^ a))
            (PowerSeries.coeff p.2 s)

/-- The truncated exponential of `T` and that of `-T` are inverse power series when `T` has zero
constant term. -/
theorem truncExp_mul_truncExp_neg {A : Type*} [Ring A] [Algebra ℂ A]
    (T : PowerSeries A) (h0 : PowerSeries.coeff 0 T = 0) :
    (PowerSeries.mk fun k => ∑ a ∈ Finset.range (k + 1),
      (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k ((-T) ^ a)) *
          (PowerSeries.mk fun k => ∑ a ∈ Finset.range (k + 1),
        (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k (T ^ a)) = 1 := by
  classical
  let Eneg : PowerSeries A := PowerSeries.mk fun k =>
    ∑ a ∈ Finset.range (k + 1),
      (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k ((-T) ^ a)
  let Epos : PowerSeries A := PowerSeries.mk fun k =>
    ∑ a ∈ Finset.range (k + 1),
      (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k (T ^ a)
  change Eneg * Epos = 1
  have hpow_zero : ∀ (S : PowerSeries A), PowerSeries.coeff 0 S = 0 →
      ∀ (a k : ℕ), k < a → PowerSeries.coeff k (S ^ a) = 0 := by
    intro S hS a
    induction a with
    | zero => intro k hk; omega
    | succ a ih =>
      intro k hk
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpadd : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hq : p.2 = 0
      · rw [hq, hS, mul_zero]
      · have hqpos : 0 < p.2 := Nat.pos_of_ne_zero hq
        have hplt : p.1 < a := by omega
        rw [ih p.1 hplt, zero_mul]
  have hzT : ∀ (a k : ℕ), k < a → PowerSeries.coeff k (T ^ a) = 0 := by
    intro a k hk
    exact hpow_zero T h0 a k hk
  have hmul : ∀ a b : ℕ,
      ((-T) ^ a) * (T ^ b) = ((-1 : ℂ) ^ a) • (T ^ (a + b)) := by
    intro a b
    have hsmul_neg : (-T : PowerSeries A) = (-1 : ℂ) • T :=
      (neg_one_smul (R := ℂ) T).symm
    rw [hsmul_neg, smul_pow, smul_mul_assoc, ← pow_add]
  have hbin : ∀ k : ℕ,
      (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        ((-1 : ℂ) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹) *
          ((1 : ℂ) ^ ab.2 * (ab.2.factorial : ℂ)⁻¹)) =
        ((-1 : ℂ) + 1) ^ k * (k.factorial : ℂ)⁻¹ := by
    intro k
    rw [(Commute.all (-1 : ℂ) (1 : ℂ)).add_pow', Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    obtain rfl : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have h1 : ((ab.1 + ab.2).choose ab.1 : ℂ) * ab.1.factorial * ab.2.factorial =
        (ab.1 + ab.2).factorial := by
      rw [show (ab.1 + ab.2).choose ab.1 = (ab.1 + ab.2).choose ab.2 from by
        rw [← Nat.choose_symm (Nat.le_add_right ab.1 ab.2), Nat.add_sub_cancel_left]]
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial ab.1 ab.2
    have h2 : (ab.1.factorial : ℂ) ≠ 0 := by exact_mod_cast ab.1.factorial_ne_zero
    have h3 : (ab.2.factorial : ℂ) ≠ 0 := by exact_mod_cast ab.2.factorial_ne_zero
    have h4 : ((ab.1 + ab.2).factorial : ℂ) ≠ 0 := by
      exact_mod_cast (ab.1 + ab.2).factorial_ne_zero
    rw [nsmul_eq_mul, ← h1]
    rw [← h1] at h4
    have h5 := left_ne_zero_of_mul (left_ne_zero_of_mul h4)
    field_simp
  have hscalar : ∀ k : ℕ,
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ p.1)) =
        if k = 0 then 1 else 0 := by
    intro k
    calc
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ p.1)
        = ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
            ((-1 : ℂ) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹) *
              ((1 : ℂ) ^ ab.2 * (ab.2.factorial : ℂ)⁻¹) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            ring
      _ = ((-1 : ℂ) + 1) ^ k * (k.factorial : ℂ)⁻¹ := hbin k
      _ = if k = 0 then 1 else 0 := by
            by_cases hk : k = 0
            · subst k; norm_num
            · rw [show (-1 : ℂ) + 1 = 0 by ring]
              rw [zero_pow hk, zero_mul, ite_eq_right hk]
  ext n
  have hleft : PowerSeries.coeff n (Eneg * Epos) =
      ∑ a ∈ Finset.range (n + 1),
        (a.factorial : ℂ)⁻¹ • PowerSeries.coeff n ((-T) ^ a * Epos) := by
    exact coeff_truncExpNeg_mul T h0 Epos n
  have hEpos_coeff : ∀ q : ℕ, q ≤ n →
      PowerSeries.coeff q Epos =
        ∑ b ∈ Finset.range (n + 1),
          (b.factorial : ℂ)⁻¹ • PowerSeries.coeff q (T ^ b) := by
    intro q hq
    change PowerSeries.coeff q
      (PowerSeries.mk fun k => ∑ b ∈ Finset.range (k + 1),
        (b.factorial : ℂ)⁻¹ • PowerSeries.coeff k (T ^ b)) = _
    rw [PowerSeries.coeff_mk]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hq)) ?_
    intro b hb hbnot
    rw [Finset.mem_range] at hb hbnot
    have hqb : q < b := by omega
    simp [hzT b q hqb]
  have hright_expand : ∀ a : ℕ,
      PowerSeries.coeff n ((-T) ^ a * Epos) =
        ∑ b ∈ Finset.range (n + 1),
          (b.factorial : ℂ)⁻¹ • PowerSeries.coeff n ((-T) ^ a * T ^ b) := by
    intro a
    rw [PowerSeries.coeff_mul]
    calc
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 ((-T) ^ a) * PowerSeries.coeff p.2 Epos
        = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            PowerSeries.coeff p.1 ((-T) ^ a) *
              (∑ b ∈ Finset.range (n + 1),
                (b.factorial : ℂ)⁻¹ • PowerSeries.coeff p.2 (T ^ b)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hEpos_coeff p.2 (by have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            ∑ b ∈ Finset.range (n + 1),
              PowerSeries.coeff p.1 ((-T) ^ a) *
                ((b.factorial : ℂ)⁻¹ • PowerSeries.coeff p.2 (T ^ b)) := by
          simp only [Finset.mul_sum]
      _ = ∑ b ∈ Finset.range (n + 1),
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              PowerSeries.coeff p.1 ((-T) ^ a) *
                ((b.factorial : ℂ)⁻¹ • PowerSeries.coeff p.2 (T ^ b)) := by
          rw [Finset.sum_comm]
      _ = ∑ b ∈ Finset.range (n + 1),
            (b.factorial : ℂ)⁻¹ •
              PowerSeries.coeff n ((-T) ^ a * T ^ b) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [PowerSeries.coeff_mul]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          exact mul_smul_comm ((b.factorial : ℂ)⁻¹)
            (PowerSeries.coeff p.1 ((-T) ^ a))
            (PowerSeries.coeff p.2 (T ^ b))
  have hstep1 :
      (∑ a ∈ Finset.range (n + 1),
        (a.factorial : ℂ)⁻¹ • PowerSeries.coeff n ((-T) ^ a * Epos)) =
      ∑ a ∈ Finset.range (n + 1),
        ∑ b ∈ Finset.range (n + 1),
          ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) •
            PowerSeries.coeff n ((-T) ^ a * T ^ b) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hright_expand a]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [smul_smul]
  have hstep2 :
      (∑ a ∈ Finset.range (n + 1),
        ∑ b ∈ Finset.range (n + 1),
          ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) •
            PowerSeries.coeff n ((-T) ^ a * T ^ b)) =
      ∑ a ∈ Finset.range (n + 1),
        ∑ b ∈ Finset.range (n + 1),
          ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ a) •
            PowerSeries.coeff n (T ^ (a + b)) := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [hmul a b, PowerSeries.coeff_smul, smul_smul]
  have hstep3 :
      (∑ a ∈ Finset.range (n + 1),
        ∑ b ∈ Finset.range (n + 1),
          ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ a) •
            PowerSeries.coeff n (T ^ (a + b))) =
      ∑ a ∈ Finset.range (n + 1),
        ∑ b ∈ Finset.range (n + 1 - a),
          ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ a) •
            PowerSeries.coeff n (T ^ (a + b)) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    refine (Finset.sum_subset (Finset.range_mono (Nat.sub_le (n + 1) a)) ?_).symm
    intro b hb hbnot
    rw [Finset.mem_range] at hb hbnot
    have hbge : n + 1 - a ≤ b := by omega
    have hgt : n < a + b := by omega
    have hz : PowerSeries.coeff n (T ^ (a + b)) = 0 := hzT (a + b) n hgt
    simp [hz]
  have hstep4 :
      (∑ a ∈ Finset.range (n + 1),
        ∑ b ∈ Finset.range (n + 1 - a),
          ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ a) •
            PowerSeries.coeff n (T ^ (a + b))) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ p.1) •
            PowerSeries.coeff n (T ^ (p.1 + p.2)) := by
    exact (Finset.Nat.sum_range_sum_antidiagonal
      (fun a b : ℕ =>
        ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ a) •
          PowerSeries.coeff n (T ^ (a + b))) (n + 1)).symm
  have hstep5 :
      (∑ k ∈ Finset.range (n + 1),
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ p.1) •
            PowerSeries.coeff n (T ^ (p.1 + p.2))) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ p.1)) •
            PowerSeries.coeff n (T ^ k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpk : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hpk]
  have hstep6 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ p.1)) •
            PowerSeries.coeff n (T ^ k)) =
      ∑ k ∈ Finset.range (n + 1),
        (if k = 0 then (1 : ℂ) else 0) • PowerSeries.coeff n (T ^ k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hscalar k]
  have hcollapse :
      (∑ k ∈ Finset.range (n + 1),
        (if k = 0 then (1 : ℂ) else 0) • PowerSeries.coeff n (T ^ k)) =
      PowerSeries.coeff n (1 : PowerSeries A) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      rw [ite_eq_right hk0, zero_smul]
    · intro h0mem
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0mem
  exact hleft.trans (hstep1.trans (hstep2.trans (hstep3.trans
    (hstep4.trans (hstep5.trans (hstep6.trans hcollapse))))))

/-- For a Laurent series `s` with no negative coefficients, multiplying by the truncated
exponential of `-T` is the finite sum over `a` of the coefficients of `(-T)^a * s`. -/
theorem coeff_truncExpNeg_mul_laurent {A : Type*} [Ring A] [Algebra ℂ A]
    (T : PowerSeries A) (h0 : PowerSeries.coeff 0 T = 0)
    (s : LaurentSeries A) (hs : ∀ k : ℤ, k < 0 → s.coeff k = 0) (k : ℤ) :
    (HahnSeries.ofPowerSeries ℤ A
        (PowerSeries.mk fun n => ∑ a ∈ Finset.range (n + 1),
          (a.factorial : ℂ)⁻¹ • PowerSeries.coeff n ((-T) ^ a)) * s).coeff k =
      ∑ a ∈ Finset.range (k.toNat + 1), (a.factorial : ℂ)⁻¹ •
        (HahnSeries.ofPowerSeries ℤ A ((-T) ^ a) * s).coeff k := by
  classical
  let t : PowerSeries A := PowerSeries.mk fun n => s.coeff (n : ℤ)
  have hof_neg : ∀ (u : PowerSeries A) (m : ℤ), m < 0 →
      (HahnSeries.ofPowerSeries ℤ A u).coeff m = 0 := by
    intro u m hm
    rw [HahnSeries.ofPowerSeries_apply]
    refine HahnSeries.embDomain_notin_image_support ?_
    rintro ⟨r, hr, hrm⟩
    have h0 : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
    have hrm' : (r : ℤ) = m := hrm
    omega
  have hto : HahnSeries.ofPowerSeries ℤ A t = s := by
    ext n
    by_cases hn : 0 ≤ n
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    · have hneg : n < 0 := lt_of_not_ge hn
      rw [hs n hneg]
      exact hof_neg t n hneg
  have hmap : ∀ x : PowerSeries A,
      (HahnSeries.ofPowerSeries ℤ A x) * (HahnSeries.ofPowerSeries ℤ A t) =
        HahnSeries.ofPowerSeries ℤ A (x * t) := by
    intro x
    exact ((HahnSeries.ofPowerSeries ℤ A).map_mul x t).symm
  rw [← hto]
  simp_rw [hmap]
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simpa only [Int.toNat_natCast, HahnSeries.ofPowerSeries_apply_coeff] using
      coeff_truncExpNeg_mul T h0 t n
  · have hkneg : k < 0 := lt_of_not_ge hk
    have hkto : k.toNat = 0 := Int.toNat_of_nonpos (le_of_lt hkneg)
    rw [hof_neg
      ((PowerSeries.mk fun n => ∑ a ∈ Finset.range (n + 1),
        (a.factorial : ℂ)⁻¹ • PowerSeries.coeff n ((-T) ^ a)) * t) k hkneg]
    rw [hkto]
    simp [hof_neg t k hkneg]

end HodgeAtoms
