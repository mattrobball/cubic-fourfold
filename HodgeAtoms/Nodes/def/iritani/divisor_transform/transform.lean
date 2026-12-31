module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_ordinary_discrete_mode.api
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Polynomial.Eval.Degree

public noncomputable section

open scoped Classical BigOperators
open HahnSeries

namespace HodgeAtoms

/-! ### A1: the discrete-mode transform `divisorTransform`

This file proves the algebraic part of Iritani's discrete Fourier transform:
over a coefficient ring `LaurentPolynomial H` (with loop variable `z = T 1`),
the transform `F` of a Laurent series in `L^{-1}` is determined by `F 1 = 1`
and `F(L g) = (e + S + z S d/dS) F(g)`. We also compute it on partial
fractions and identify its discrete modes. -/

section Generic

variable {H : Type*} [Ring H]

/-- Coefficients of the transform of positive powers `L^m`, written in powers
`S^k`. The recursion is `F(L^{m+1}) = (e + S + z S d/dS) F(L^m)`. -/
def divisorTransformPosCoeff (e : LaurentPolynomial H) : ℕ → ℕ → LaurentPolynomial H
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => e * divisorTransformPosCoeff e m 0
  | m + 1, k + 1 =>
      divisorTransformPosCoeff e m k +
        (e + ((k + 1 : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1) *
          divisorTransformPosCoeff e m (k + 1)

/-- Coefficients of the transform of negative powers `L^{-j}`, written in
powers `S^{-(j+k)}`. -/
def divisorTransformNegCoeff (e : LaurentPolynomial H) : ℕ → ℕ → LaurentPolynomial H
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, k =>
      Nat.rec (motive := fun _ => LaurentPolynomial H) 1
        (fun i ih =>
          divisorTransformNegCoeff e j (i + 1) -
            (e - ((j + 1 + i : ℕ) : LaurentPolynomial H) *
              LaurentPolynomial.T 1) * ih)
        k

@[simp] theorem divisorTransformPosCoeff_zero_zero (e : LaurentPolynomial H) :
    divisorTransformPosCoeff e 0 0 = 1 := by simp [divisorTransformPosCoeff]

@[simp] theorem divisorTransformPosCoeff_zero_succ (e : LaurentPolynomial H) (k : ℕ) :
    divisorTransformPosCoeff e 0 (k + 1) = 0 := by simp [divisorTransformPosCoeff]

@[simp] theorem divisorTransformPosCoeff_succ_zero (e : LaurentPolynomial H) (m : ℕ) :
    divisorTransformPosCoeff e (m + 1) 0 =
      e * divisorTransformPosCoeff e m 0 := by simp [divisorTransformPosCoeff]

@[simp] theorem divisorTransformPosCoeff_succ_succ (e : LaurentPolynomial H) (m k : ℕ) :
    divisorTransformPosCoeff e (m + 1) (k + 1) =
      divisorTransformPosCoeff e m k +
        (e + ((k + 1 : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1) *
          divisorTransformPosCoeff e m (k + 1) := by simp [divisorTransformPosCoeff]

@[simp] theorem divisorTransformNegCoeff_zero_zero (e : LaurentPolynomial H) :
    divisorTransformNegCoeff e 0 0 = 1 := by simp [divisorTransformNegCoeff]

@[simp] theorem divisorTransformNegCoeff_zero_succ (e : LaurentPolynomial H) (k : ℕ) :
    divisorTransformNegCoeff e 0 (k + 1) = 0 := by simp [divisorTransformNegCoeff]

@[simp] theorem divisorTransformNegCoeff_succ_zero (e : LaurentPolynomial H) (j : ℕ) :
    divisorTransformNegCoeff e (j + 1) 0 = 1 := by simp [divisorTransformNegCoeff]

@[simp] theorem divisorTransformNegCoeff_succ_succ (e : LaurentPolynomial H) (j k : ℕ) :
    divisorTransformNegCoeff e (j + 1) (k + 1) =
      divisorTransformNegCoeff e j (k + 1) -
        (e - ((j + 1 + k : ℕ) : LaurentPolynomial H) *
          LaurentPolynomial.T 1) * divisorTransformNegCoeff e (j + 1) k := by
  simp [divisorTransformNegCoeff]

theorem divisorTransformPosCoeff_eq_zero_of_lt (e : LaurentPolynomial H) {m k : ℕ}
    (h : m < k) : divisorTransformPosCoeff e m k = 0 := by
  induction m generalizing k with
  | zero =>
      cases k with
      | zero => exact absurd h (Nat.lt_irrefl 0)
      | succ k => simp
  | succ m ih =>
      cases k with
      | zero => exact absurd h (Nat.not_lt_zero _)
      | succ k =>
          rw [divisorTransformPosCoeff_succ_succ]
          have hmk : m < k := Nat.lt_of_succ_lt_succ h
          rw [ih hmk, ih (Nat.lt_succ_of_lt hmk)]
          simp

theorem divisorTransformPosCoeff_self (e : LaurentPolynomial H) (m : ℕ) :
    divisorTransformPosCoeff e m m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [divisorTransformPosCoeff_succ_succ, ih,
        divisorTransformPosCoeff_eq_zero_of_lt e (Nat.lt_succ_self m), mul_zero, add_zero]

theorem divisorTransformNegCoeff_zero_second (e : LaurentPolynomial H) (j : ℕ) :
    divisorTransformNegCoeff e j 0 = 1 := by
  cases j with
  | zero => simp
  | succ j => simp

theorem divisorTransformNegCoeff_recurrence (e : LaurentPolynomial H) (n k : ℕ) :
    divisorTransformNegCoeff e n (k + 1) =
      divisorTransformNegCoeff e (n + 1) (k + 1) +
        (e - (((n + 1 + k : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1)) *
          divisorTransformNegCoeff e (n + 1) k := by
  rw [divisorTransformNegCoeff_succ_succ]
  exact (sub_add_cancel _ _).symm

/-- The coefficient `c(e,j,i)`: coefficient of `S^{-i}` in the transform of
`L^{-j}`. It vanishes for `i < j`. -/
def divisorTransformCoeff (e : LaurentPolynomial H) (j i : ℤ) : LaurentPolynomial H :=
  if 0 ≤ j then
    if j ≤ i then divisorTransformNegCoeff e j.toNat (i - j).toNat else 0
  else
    if j ≤ i ∧ i ≤ 0 then divisorTransformPosCoeff e (-j).toNat (-i).toNat else 0

theorem divisorTransformCoeff_of_nonneg {e : LaurentPolynomial H} {j i : ℤ} (hj : 0 ≤ j) :
    divisorTransformCoeff e j i =
      if j ≤ i then divisorTransformNegCoeff e j.toNat (i - j).toNat else 0 := by
  unfold divisorTransformCoeff
  rw [if_pos hj]

theorem divisorTransformCoeff_of_neg {e : LaurentPolynomial H} {j i : ℤ} (hj : ¬ 0 ≤ j) :
    divisorTransformCoeff e j i =
      if j ≤ i ∧ i ≤ 0 then divisorTransformPosCoeff e (-j).toNat (-i).toNat else 0 := by
  unfold divisorTransformCoeff
  rw [if_neg hj]

theorem divisorTransformCoeff_nat (e : LaurentPolynomial H) (n : ℕ) (i : ℤ) :
    divisorTransformCoeff e (n : ℤ) i =
      if (n : ℤ) ≤ i then divisorTransformNegCoeff e n (i - n).toNat else 0 := by
  rw [divisorTransformCoeff_of_nonneg (e := e) (j := (n : ℤ)) (i := i)
    (by exact_mod_cast Nat.zero_le n)]
  simp

theorem divisorTransformCoeff_neg_of_pos (e : LaurentPolynomial H) {m : ℕ} (hm : 1 ≤ m)
    (i : ℤ) :
    divisorTransformCoeff e (-(m : ℤ)) i =
      if -(m : ℤ) ≤ i ∧ i ≤ 0 then divisorTransformPosCoeff e m (-i).toNat else 0 := by
  have hneg : ¬ (0 : ℤ) ≤ -(m : ℤ) := by omega
  rw [divisorTransformCoeff_of_neg (e := e) (j := -(m : ℤ)) (i := i) hneg]
  simp

theorem divisorTransformCoeff_zero (e : LaurentPolynomial H) (i : ℤ) :
    divisorTransformCoeff e 0 i = if i = 0 then 1 else 0 := by
  by_cases hi0 : i = 0
  · subst i
    rw [divisorTransformCoeff_of_nonneg (e := e) (j := (0 : ℤ)) (i := (0 : ℤ))
      (by norm_num)]
    simp
  · rw [if_neg hi0]
    by_cases hi : 0 ≤ i
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k : ℤ) + 1 := ⟨(i - 1).toNat, by omega⟩
      rw [divisorTransformCoeff_of_nonneg (e := e) (j := (0 : ℤ)) (i := (k : ℤ) + 1)
        (by norm_num)]
      simp
    · rw [divisorTransformCoeff_of_nonneg (e := e) (j := (0 : ℤ)) (i := i)
        (by norm_num)]
      have hnot : ¬ (0 : ℤ) ≤ i := hi
      simp [hnot]

theorem divisorTransformCoeff_eq_zero_of_lt (e : LaurentPolynomial H) {j i : ℤ}
    (h : i < j) : divisorTransformCoeff e j i = 0 := by
  by_cases hj : 0 ≤ j
  · rw [divisorTransformCoeff_of_nonneg (e := e) hj]
    have hnot : ¬ j ≤ i := not_le.mpr h
    simp [hnot]
  · rw [divisorTransformCoeff_of_neg (e := e) hj]
    have hnot : ¬ j ≤ i := not_le.mpr h
    simp [hnot]

theorem divisorTransformCoeff_self (e : LaurentPolynomial H) (j : ℤ) :
    divisorTransformCoeff e j j = 1 := by
  by_cases hj : 0 ≤ j
  · rw [divisorTransformCoeff_of_nonneg (e := e) hj]
    simp [divisorTransformNegCoeff_zero_second]
  · rw [divisorTransformCoeff_of_neg (e := e) hj]
    have hle : j ≤ 0 := by omega
    have hle' : j ≤ j := le_refl j
    have hto : (j - j).toNat = 0 := by simp
    simp only [hle', hle, and_self, if_true, hto, Int.toNat_zero]
    exact divisorTransformPosCoeff_self e ((-j).toNat)

theorem divisorTransformCoeff_sub_succ (e : LaurentPolynomial H) (j i : ℤ) :
    divisorTransformCoeff e (j - 1) i =
      divisorTransformCoeff e j (i + 1) +
        (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) *
          divisorTransformCoeff e j i := by
  by_cases hj : 0 ≤ j
  · by_cases hj0 : j = 0
    · subst j
      have hzero_sub : (0 : ℤ) - 1 = -1 := by norm_num
      rw [hzero_sub]
      rcases lt_trichotomy i (-1) with hlt | rfl | hgt
      · have hneg : ¬ (0 : ℤ) ≤ (-1 : ℤ) := by norm_num
        have hn1 : ¬ ((-1 : ℤ) ≤ i ∧ i ≤ 0) := by omega
        have hc1 : divisorTransformCoeff e 0 (i + 1) = 0 := by
          rw [divisorTransformCoeff_of_nonneg (e := e) (j := (0 : ℤ)) (i := i + 1)
            (by norm_num)]
          have hnot : ¬ (0 : ℤ) ≤ i + 1 := by omega
          simp [hnot]
        have hc2 : divisorTransformCoeff e 0 i = 0 := by
          rw [divisorTransformCoeff_of_nonneg (e := e) (j := (0 : ℤ)) (i := i)
            (by norm_num)]
          have hnot : ¬ (0 : ℤ) ≤ i := by omega
          simp [hnot]
        rw [divisorTransformCoeff_of_neg (e := e) (j := (-1 : ℤ)) (i := i) hneg,
          if_neg hn1, hc1, hc2]
        simp
      · have hneg : ¬ (0 : ℤ) ≤ (-1 : ℤ) := by norm_num
        have hto : (-(-1 : ℤ)).toNat = 1 := by norm_num
        have hnegadd : (-1 : ℤ) + 1 = 0 := by norm_num
        rw [hnegadd]
        have hL : divisorTransformCoeff e (-1) (-1) = 1 := by
          rw [divisorTransformCoeff_of_neg (e := e) (j := (-1 : ℤ)) (i := (-1 : ℤ)) hneg]
          simp only [show (-1 : ℤ) ≤ -1 by norm_num, show (-1 : ℤ) ≤ 0 by norm_num,
            and_self, ite_true, hto, divisorTransformPosCoeff_self e 1]
        have hc1 : divisorTransformCoeff e 0 0 = 1 := by
          rw [divisorTransformCoeff_zero]; simp
        have hc2 : divisorTransformCoeff e 0 (-1) = 0 := by
          rw [divisorTransformCoeff_zero]; norm_num
        rw [hL, hc1, hc2]
        simp
      · by_cases hi0 : i = 0
        · subst i
          have hzero_one : (0 : ℤ) + 1 = 1 := by norm_num
          rw [hzero_one]
          have hneg : ¬ (0 : ℤ) ≤ (-1 : ℤ) := by norm_num
          have hL : divisorTransformCoeff e (-1) 0 = e := by
            rw [divisorTransformCoeff_of_neg (e := e) (j := (-1 : ℤ)) (i := 0) hneg]
            have hto1 : (-(-1 : ℤ)).toNat = 1 := by norm_num
            have hto0 : (-(0 : ℤ)).toNat = 0 := by norm_num
            simp only [show (-1 : ℤ) ≤ 0 by norm_num, le_refl (0 : ℤ), and_self, ite_true,
              hto1, hto0, divisorTransformPosCoeff_succ_zero,
              divisorTransformPosCoeff_zero_zero, mul_one]
          have hc1 : divisorTransformCoeff e 0 1 = 0 := by
            rw [divisorTransformCoeff_zero]; norm_num
          have hc2 : divisorTransformCoeff e 0 0 = 1 := by
            rw [divisorTransformCoeff_zero]; simp
          rw [hL, hc1, hc2]
          simp
        · have hneg : ¬ (0 : ℤ) ≤ (-1 : ℤ) := by norm_num
          have hn1 : ¬ ((-1 : ℤ) ≤ i ∧ i ≤ 0) := by omega
          have hc1 : divisorTransformCoeff e 0 (i + 1) = 0 := by
            rw [divisorTransformCoeff_zero]
            have hne : i + 1 ≠ 0 := by omega
            simp [hne]
          have hc2 : divisorTransformCoeff e 0 i = 0 := by
            rw [divisorTransformCoeff_zero]
            simp [hi0]
          rw [divisorTransformCoeff_of_neg (e := e) (j := (-1 : ℤ)) (i := i) hneg,
            if_neg hn1, hc1, hc2]
          simp
    · have hjpos : 0 < j := lt_of_le_of_ne hj (Ne.symm hj0)
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
      have hsub : ((n : ℤ) + 1) - 1 = (n : ℤ) := by ring
      have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hsub, hcast]
      by_cases hi : ((n + 1 : ℕ) : ℤ) ≤ i
      · let k : ℕ := (i - ((n + 1 : ℕ) : ℤ)).toNat
        have hk : (k : ℤ) = i - ((n + 1 : ℕ) : ℤ) :=
          Int.toNat_of_nonneg (by omega)
        have hieq : i = ((n + 1 : ℕ) : ℤ) + k := by omega
        rw [hieq]
        rw [divisorTransformCoeff_nat e n (((n + 1 : ℕ) : ℤ) + k),
          if_pos (by omega),
          show (((n + 1 : ℕ) : ℤ) + k) - (n : ℤ) = ((k + 1 : ℕ) : ℤ) by
            push_cast; ring,
          Int.toNat_natCast,
          divisorTransformCoeff_nat e (n + 1) ((((n + 1 : ℕ) : ℤ) + k) + 1),
          if_pos (by omega),
          show ((((n + 1 : ℕ) : ℤ) + k) + 1) - ((n + 1 : ℕ) : ℤ) =
            ((k + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast,
          divisorTransformCoeff_nat e (n + 1) (((n + 1 : ℕ) : ℤ) + k),
          if_pos (by omega),
          show (((n + 1 : ℕ) : ℤ) + k) - ((n + 1 : ℕ) : ℤ) = (k : ℤ) by
            push_cast; ring,
          Int.toNat_natCast]
        have hcast2 : (((((n + 1 : ℕ) : ℤ) + k : ℤ)) : LaurentPolynomial H)
            = ((n + 1 + k : ℕ) : LaurentPolynomial H) := by
          push_cast; rfl
        rw [hcast2, divisorTransformNegCoeff_recurrence e n k]
      · have hile : i ≤ (n : ℤ) := by omega
        by_cases hieq : i = (n : ℤ)
        · subst i
          rw [divisorTransformCoeff_nat e n (n : ℤ),
            divisorTransformCoeff_nat e (n + 1) ((n : ℤ) + 1),
            divisorTransformCoeff_nat e (n + 1) (n : ℤ)]
          have hcast2 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hcast2,
            if_pos (by omega), if_pos (by omega), if_neg (by omega)]
          have h1 : (n : ℤ) - (n : ℤ) = 0 := by ring
          have h2 : ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = 0 := by ring
          rw [h1, h2, Int.toNat_zero, divisorTransformNegCoeff_zero_second,
            divisorTransformNegCoeff_zero_second]
          simp
        · have hilt : i < (n : ℤ) := by omega
          rw [divisorTransformCoeff_nat e n i,
            divisorTransformCoeff_nat e (n + 1) (i + 1),
            divisorTransformCoeff_nat e (n + 1) i,
            if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          simp
  · have hjneg : j < 0 := lt_of_not_ge hj
    let m : ℕ := (-j).toNat
    have hmcast : (m : ℤ) = -j := Int.toNat_of_nonneg (by omega)
    have hm : 1 ≤ m := by omega
    have hjm : j = -(m : ℤ) := by omega
    rw [hjm]
    have hsub : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hsub]
    have hm1 : 1 ≤ m + 1 := by omega
    by_cases hipos : 0 < i
    · have hn1 : ¬ (-((m + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) := by omega
      have hn2 : ¬ (-(m : ℤ) ≤ i + 1 ∧ i + 1 ≤ 0) := by omega
      have hn3 : ¬ (-(m : ℤ) ≤ i ∧ i ≤ 0) := by omega
      rw [divisorTransformCoeff_neg_of_pos e hm1 i,
        divisorTransformCoeff_neg_of_pos e hm (i + 1),
        divisorTransformCoeff_neg_of_pos e hm i,
        if_neg hn1, if_neg hn2, if_neg hn3]
      simp
    · by_cases hlow : i < -((m + 1 : ℕ) : ℤ)
      · have hn1 : ¬ (-((m + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) := by omega
        have hn2 : ¬ (-(m : ℤ) ≤ i + 1 ∧ i + 1 ≤ 0) := by omega
        have hn3 : ¬ (-(m : ℤ) ≤ i ∧ i ≤ 0) := by omega
        rw [divisorTransformCoeff_neg_of_pos e hm1 i,
          divisorTransformCoeff_neg_of_pos e hm (i + 1),
          divisorTransformCoeff_neg_of_pos e hm i,
          if_neg hn1, if_neg hn2, if_neg hn3]
        simp
      · have hle0 : i ≤ 0 := by omega
        let k : ℕ := (-i).toNat
        have hk : (k : ℤ) = -i := Int.toNat_of_nonneg (by omega)
        have hieq : i = -(k : ℤ) := by omega
        have hk_le : k ≤ m + 1 := by omega
        rw [hieq]
        by_cases hk0 : k = 0
        · rw [hk0]
          simp only [Int.natCast_zero, neg_zero, zero_add, Int.cast_zero,
            zero_mul, sub_zero]
          have hL : divisorTransformCoeff e (-((m + 1 : ℕ) : ℤ)) 0 =
              divisorTransformPosCoeff e (m + 1) 0 := by
            rw [divisorTransformCoeff_neg_of_pos e hm1 0]
            have hc : -((m + 1 : ℕ) : ℤ) ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ 0 := by omega
            rw [if_pos hc]
            simp
          have hR1 : divisorTransformCoeff e (-(m : ℤ)) 1 = 0 := by
            rw [divisorTransformCoeff_neg_of_pos e hm 1]
            have hc : ¬ (-(m : ℤ) ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ 0) := by omega
            rw [if_neg hc]
          have hR2 : divisorTransformCoeff e (-(m : ℤ)) 0 =
              divisorTransformPosCoeff e m 0 := by
            rw [divisorTransformCoeff_neg_of_pos e hm 0]
            have hc : -(m : ℤ) ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ 0 := by omega
            rw [if_pos hc]
            simp
          rw [hL, hR1, hR2]
          simp [divisorTransformPosCoeff_succ_zero]
        · by_cases hkmax : k = m + 1
          · rw [hkmax]
            have hL : divisorTransformCoeff e (-((m + 1 : ℕ) : ℤ))
                (-((m + 1 : ℕ) : ℤ)) = 1 := divisorTransformCoeff_self e _
            have hi1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
            rw [hi1, hL]
            have hR1 : divisorTransformCoeff e (-(m : ℤ)) (-(m : ℤ)) = 1 :=
              divisorTransformCoeff_self e _
            have hR2 : divisorTransformCoeff e (-(m : ℤ))
                (-((m + 1 : ℕ) : ℤ)) = 0 := by
              apply divisorTransformCoeff_eq_zero_of_lt e
              omega
            rw [hR1, hR2]
            simp
          · have hkle_m : k ≤ m := by omega
            have hkpos : 1 ≤ k := by omega
            obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
            rw [hk']
            have hL : divisorTransformCoeff e (-((m + 1 : ℕ) : ℤ))
                (-((k' + 1 : ℕ) : ℤ)) =
                divisorTransformPosCoeff e (m + 1) (k' + 1) := by
              rw [divisorTransformCoeff_neg_of_pos e hm1 (-((k' + 1 : ℕ) : ℤ))]
              have hc : -((m + 1 : ℕ) : ℤ) ≤ -((k' + 1 : ℕ) : ℤ) ∧
                  -((k' + 1 : ℕ) : ℤ) ≤ 0 := by omega
              rw [if_pos hc]
              simp
            have hi1 : -((k' + 1 : ℕ) : ℤ) + 1 = -(k' : ℤ) := by push_cast; ring
            rw [hi1, hL]
            have hR1 : divisorTransformCoeff e (-(m : ℤ)) (-(k' : ℤ)) =
                divisorTransformPosCoeff e m k' := by
              rw [divisorTransformCoeff_neg_of_pos e hm (-(k' : ℤ))]
              have hc : -(m : ℤ) ≤ -(k' : ℤ) ∧ -(k' : ℤ) ≤ 0 := by omega
              rw [if_pos hc]
              simp
            have hR2 : divisorTransformCoeff e (-(m : ℤ))
                (-((k' + 1 : ℕ) : ℤ)) =
                divisorTransformPosCoeff e m (k' + 1) := by
              rw [divisorTransformCoeff_neg_of_pos e hm (-((k' + 1 : ℕ) : ℤ))]
              have hc : -(m : ℤ) ≤ -((k' + 1 : ℕ) : ℤ) ∧
                  -((k' + 1 : ℕ) : ℤ) ≤ 0 := by omega
              rw [if_pos hc]
              simp
            have hscalar : (e - ((-((k' + 1 : ℕ) : ℤ) : ℤ) : LaurentPolynomial H) *
                LaurentPolynomial.T 1)
                = e + ((k' + 1 : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1 := by
              rw [Int.cast_neg, Int.cast_natCast, neg_mul, sub_neg_eq_add]
            rw [hR1, hR2, hscalar]
            exact (divisorTransformPosCoeff_succ_succ e m k').symm
/-- The operator `e + S + z S d/dS` on Laurent series in `1/S`. -/
def divisorOperator (e : LaurentPolynomial H)
    (f : LaurentSeries (LaurentPolynomial H)) :
    LaurentSeries (LaurentPolynomial H) :=
  let c : ℤ → LaurentPolynomial H := fun i : ℤ =>
    f.coeff (i + 1) +
      (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) * f.coeff i
  { coeff := c
    isPWO_support' := by
      have hb : BddBelow (Function.support c) :=
        ⟨f.order - 1, by
          intro i hi
          by_contra h
          have hi_lt : i < f.order - 1 := lt_of_not_ge h
          have h1 : f.coeff (i + 1) = 0 := by
            apply HahnSeries.coeff_eq_zero_of_lt_order
            omega
          have h2 : f.coeff i = 0 := by
            apply HahnSeries.coeff_eq_zero_of_lt_order
            omega
          have hc : c i = 0 := by
            dsimp only [c]
            rw [h1, h2, mul_zero, add_zero]
          exact hi hc⟩
      exact hb.isWF.isPWO }

@[simp] theorem divisorOperator_coeff (e : LaurentPolynomial H)
    (f : LaurentSeries (LaurentPolynomial H)) (i : ℤ) :
    (divisorOperator e f).coeff i =
      f.coeff (i + 1) +
        (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) * f.coeff i := by
  rfl

theorem divisorOperator_injective (e : LaurentPolynomial H) :
    Function.Injective (divisorOperator e) := by
  intro f g hfg
  by_contra hne
  let d : LaurentSeries (LaurentPolynomial H) := f - g
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  let i0 : ℤ := d.order
  have hcoeff : d.coeff i0 ≠ 0 := by
    intro h0
    exact hd ((HahnSeries.coeff_order_eq_zero (x := d)).mp h0)
  have hprev : d.coeff (i0 - 1) = 0 := by
    apply HahnSeries.coeff_eq_zero_of_lt_order
    omega
  have hc := congrArg (fun h : LaurentSeries (LaurentPolynomial H) => h.coeff (i0 - 1)) hfg
  simp only [divisorOperator_coeff] at hc
  have hstep : i0 - 1 + 1 = i0 := by ring
  rw [hstep] at hc
  have hfprev : f.coeff (i0 - 1) = g.coeff (i0 - 1) := by
    have : d.coeff (i0 - 1) = f.coeff (i0 - 1) - g.coeff (i0 - 1) := by
      simp [d, HahnSeries.coeff_sub]
    rw [hprev] at this
    exact sub_eq_zero.mp this.symm
  -- rewrite the two coefficient values in hc using `d`
  have hfeq : f.coeff i0 = g.coeff i0 := by
    have hL : f.coeff i0 = g.coeff i0 := by
      have hc' := hc
      rw [hfprev] at hc'
      have hcancel :
          f.coeff i0 + (e - ((i0 - 1 : ℤ) : LaurentPolynomial H) *
            LaurentPolynomial.T 1) * g.coeff (i0 - 1)
            = g.coeff i0 + (e - ((i0 - 1 : ℤ) : LaurentPolynomial H) *
            LaurentPolynomial.T 1) * g.coeff (i0 - 1) := hc'
      exact add_right_cancel hcancel
    exact hL
  have : d.coeff i0 = 0 := by
    simp [d, HahnSeries.coeff_sub, hfeq]
  exact hcoeff this

/-- The discrete-mode transform `F`: extend coefficientwise from the values on
monomials `L^{-j}`. -/
def divisorTransform (e : LaurentPolynomial H)
    (g : LaurentSeries (LaurentPolynomial H)) :
    LaurentSeries (LaurentPolynomial H) :=
  let c : ℤ → LaurentPolynomial H := fun i : ℤ =>
    ∑ j ∈ Finset.Icc g.order i, divisorTransformCoeff e j i * g.coeff j
  { coeff := c
    isPWO_support' := by
      have hb : BddBelow (Function.support c) :=
        ⟨g.order, by
          intro i hi
          by_contra h
          have hlt : i < g.order := lt_of_not_ge h
          have hempty : Finset.Icc g.order i = ∅ := Finset.Icc_eq_empty (not_le.mpr hlt)
          have hc : c i = 0 := by
            dsimp only [c]
            rw [hempty, Finset.sum_empty]
          exact hi hc⟩
      exact hb.isWF.isPWO }

@[simp] theorem divisorTransform_coeff (e : LaurentPolynomial H)
    (g : LaurentSeries (LaurentPolynomial H)) (i : ℤ) :
    (divisorTransform e g).coeff i =
      ∑ j ∈ Finset.Icc g.order i,
        divisorTransformCoeff e j i * g.coeff j := by
  rfl

theorem divisorTransform_coeff_from (e : LaurentPolynomial H)
    (g : LaurentSeries (LaurentPolynomial H)) {b : ℤ}
    (hb : ∀ j < b, g.coeff j = 0) (i : ℤ) :
    (divisorTransform e g).coeff i =
      ∑ j ∈ Finset.Icc b i, divisorTransformCoeff e j i * g.coeff j := by
  rw [divisorTransform_coeff]
  by_cases h : b ≤ g.order
  · refine Finset.sum_subset (Finset.Icc_subset_Icc_left h) ?_
    intro j hj hjn
    have hjle : j ≤ i := (Finset.mem_Icc.mp hj).2
    have hnot : ¬ g.order ≤ j := by
      intro hge
      exact hjn (Finset.mem_Icc.mpr ⟨hge, hjle⟩)
    have hlt : j < g.order := by omega
    rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, mul_zero]
  · have hlt : g.order < b := lt_of_not_ge h
    refine (Finset.sum_subset ?_ ?_).symm
    · intro j hj
      have hjle : j ≤ i := (Finset.mem_Icc.mp hj).2
      have hbge : b ≤ j := (Finset.mem_Icc.mp hj).1
      exact Finset.mem_Icc.mpr ⟨le_trans (le_of_lt hlt) hbge, hjle⟩
    · intro j hj hjn
      have hjle : j ≤ i := (Finset.mem_Icc.mp hj).2
      have hnot : ¬ b ≤ j := by
        intro hbj
        exact hjn (Finset.mem_Icc.mpr ⟨hbj, hjle⟩)
      have hjb : j < b := by omega
      rw [hb j hjb, mul_zero]

theorem divisorTransform_zero (e : LaurentPolynomial H) :
    divisorTransform e 0 = 0 := by
  apply HahnSeries.ext
  funext i
  simp [divisorTransform_coeff]

theorem divisorTransform_add (e : LaurentPolynomial H)
    (g h : LaurentSeries (LaurentPolynomial H)) :
    divisorTransform e (g + h) = divisorTransform e g + divisorTransform e h := by
  apply HahnSeries.ext
  funext i
  let b : ℤ := min g.order h.order
  have hb_g : ∀ j < b, g.coeff j = 0 := by
    intro j hj
    apply HahnSeries.coeff_eq_zero_of_lt_order
    exact lt_of_lt_of_le hj (min_le_left _ _)
  have hb_h : ∀ j < b, h.coeff j = 0 := by
    intro j hj
    apply HahnSeries.coeff_eq_zero_of_lt_order
    exact lt_of_lt_of_le hj (min_le_right _ _)
  have hb_gh : ∀ j < b, (g + h).coeff j = 0 := by
    intro j hj
    rw [HahnSeries.coeff_add, hb_g j hj, hb_h j hj, add_zero]
  rw [divisorTransform_coeff_from e (g + h) hb_gh i, HahnSeries.coeff_add,
    divisorTransform_coeff_from e g hb_g i, divisorTransform_coeff_from e h hb_h i]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [HahnSeries.coeff_add, mul_add]

theorem divisorTransform_mul_const (e c : LaurentPolynomial H)
    (g : LaurentSeries (LaurentPolynomial H)) :
    divisorTransform e (g * HahnSeries.single (0 : ℤ) c) =
      divisorTransform e g * HahnSeries.single (0 : ℤ) c := by
  apply HahnSeries.ext
  funext i
  have hb : ∀ j < g.order, (g * HahnSeries.single (0 : ℤ) c).coeff j = 0 := by
    intro j hj
    rw [HahnSeries.coeff_mul_single_zero, HahnSeries.coeff_eq_zero_of_lt_order hj, zero_mul]
  rw [divisorTransform_coeff_from e (g * HahnSeries.single (0 : ℤ) c) hb i,
    HahnSeries.coeff_mul_single_zero, divisorTransform_coeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [HahnSeries.coeff_mul_single_zero, mul_assoc]

theorem divisorTransform_finset_sum (e : LaurentPolynomial H) {ι : Type*}
    (s : Finset ι) (f : ι → LaurentSeries (LaurentPolynomial H)) :
    divisorTransform e (∑ i ∈ s, f i) = ∑ i ∈ s, divisorTransform e (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [divisorTransform_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, divisorTransform_add, ih]

def divisorTransformMonomial (e : LaurentPolynomial H) (m : ℕ) :
    LaurentSeries (LaurentPolynomial H) :=
  ∑ k ∈ Finset.range (m + 1),
    HahnSeries.single (-(k : ℤ)) (divisorTransformPosCoeff e m k)

theorem divisorTransformMonomial_coeff (e : LaurentPolynomial H) (m : ℕ) (i : ℤ) :
    (divisorTransformMonomial e m).coeff i =
      if i ≤ 0 ∧ -(m : ℤ) ≤ i then
        divisorTransformPosCoeff e m (-i).toNat else 0 := by
  rw [divisorTransformMonomial]
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  by_cases hcond : i ≤ 0 ∧ -(m : ℤ) ≤ i
  · rw [if_pos hcond]
    have hto : (((-i).toNat : ℕ) : ℤ) = -i := Int.toNat_of_nonneg (by omega)
    have hmem : (-i).toNat ∈ Finset.range (m + 1) := by
      rw [Finset.mem_range]
      omega
    have hieq : i = -(((-i).toNat : ℕ) : ℤ) := by omega
    rw [Finset.sum_eq_single ((-i).toNat)]
    · rw [if_pos hieq]
    · intro k hk hne
      have hne' : i ≠ -(k : ℤ) := by
        intro heq
        apply hne
        have h1 : -i = (k : ℤ) := by omega
        rw [h1, Int.toNat_natCast]
      simp [hne']
    · intro hnot
      exact absurd hmem hnot
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero
    intro k hk
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : i ≠ -(k : ℤ) := by
      intro heq
      apply hcond
      constructor <;> omega
    simp [hne]

theorem divisorTransform_single_zero_one (e : LaurentPolynomial H) :
    divisorTransform e (HahnSeries.single (0 : ℤ) (1 : LaurentPolynomial H)) =
      HahnSeries.single (0 : ℤ) (1 : LaurentPolynomial H) := by
  apply HahnSeries.ext
  funext i
  have hb : ∀ j < (0 : ℤ),
      (HahnSeries.single (0 : ℤ) (1 : LaurentPolynomial H) :
        LaurentSeries (LaurentPolynomial H)).coeff j = 0 := by
    intro j hj
    rw [HahnSeries.coeff_single]
    have : j ≠ 0 := by omega
    simp [this]
  rw [divisorTransform_coeff_from e _ hb i]
  by_cases hi : (0 : ℤ) ≤ i
  · rw [Finset.sum_eq_single (0 : ℤ)]
    · rw [HahnSeries.coeff_single, if_pos rfl, mul_one, divisorTransformCoeff_zero]
      simp
    · intro j hj hne
      rw [HahnSeries.coeff_single]
      have : j ≠ 0 := hne
      simp [this]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_refl (0 : ℤ), hi⟩) hnot
  · have hlt : i < 0 := by omega
    have hempty : Finset.Icc (0 : ℤ) i = ∅ := Finset.Icc_eq_empty (not_le.mpr hlt)
    rw [hempty, Finset.sum_empty, HahnSeries.coeff_single]
    have : i ≠ 0 := by omega
    simp [this]

@[simp] theorem divisorTransform_one (e : LaurentPolynomial H) :
    divisorTransform e 1 = 1 := by
  simpa [HahnSeries.single_zero_one] using divisorTransform_single_zero_one e

theorem divisorTransform_monomial (e : LaurentPolynomial H) (m : ℕ) :
    divisorTransform e (HahnSeries.single (-(m : ℤ)) (1 : LaurentPolynomial H)) =
      divisorTransformMonomial e m := by
  cases m with
  | zero =>
      have hzero : -((0 : ℕ) : ℤ) = (0 : ℤ) := by norm_num
      rw [hzero, divisorTransform_single_zero_one]
      simp [divisorTransformMonomial, divisorTransformPosCoeff_zero_zero,
        HahnSeries.single_zero_one]
  | succ m =>
      apply HahnSeries.ext
      funext i
      have hb : ∀ j < -((m + 1 : ℕ) : ℤ),
          (HahnSeries.single (-((m + 1 : ℕ) : ℤ)) (1 : LaurentPolynomial H) :
            LaurentSeries (LaurentPolynomial H)).coeff j = 0 := by
        intro j hj
        rw [HahnSeries.coeff_single]
        have hne : j ≠ -((m + 1 : ℕ) : ℤ) := by omega
        exact if_neg hne
      rw [divisorTransform_coeff_from e _ hb i]
      by_cases hlow : -((m + 1 : ℕ) : ℤ) ≤ i
      · rw [Finset.sum_eq_single (-((m + 1 : ℕ) : ℤ))]
        · rw [HahnSeries.coeff_single, if_pos rfl, mul_one,
            divisorTransformCoeff_neg_of_pos e (by omega : 1 ≤ m + 1) i]
          by_cases hi0 : i ≤ 0
          · rw [if_pos ⟨hlow, hi0⟩, divisorTransformMonomial_coeff e (m + 1) i,
              if_pos ⟨hi0, hlow⟩]
          · have hcond : ¬ (-((m + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) := by omega
            rw [if_neg hcond, divisorTransformMonomial_coeff e (m + 1) i]
            have hcond2 : ¬ (i ≤ 0 ∧ -((m + 1 : ℕ) : ℤ) ≤ i) := by omega
            rw [if_neg hcond2]
        · intro j hj hne
          rw [HahnSeries.coeff_single]
          have hne' : j ≠ -((m + 1 : ℕ) : ℤ) := hne
          rw [if_neg hne', mul_zero]
        · intro hnot
          exact absurd (Finset.mem_Icc.mpr ⟨le_refl (-((m + 1 : ℕ) : ℤ)), hlow⟩) hnot
      · have hlt : i < -((m + 1 : ℕ) : ℤ) := by omega
        have hempty : Finset.Icc (-((m + 1 : ℕ) : ℤ)) i = ∅ :=
          Finset.Icc_eq_empty (not_le.mpr hlt)
        rw [hempty, Finset.sum_empty, divisorTransformMonomial_coeff e (m + 1) i]
        have hcond : ¬ (i ≤ 0 ∧ -((m + 1 : ℕ) : ℤ) ≤ i) := by omega
        rw [if_neg hcond]

theorem divisorTransform_L_mul (e : LaurentPolynomial H)
    (g : LaurentSeries (LaurentPolynomial H)) :
    divisorTransform e (HahnSeries.single (-1) (1 : LaurentPolynomial H) * g) =
      divisorOperator e (divisorTransform e g) := by
  apply HahnSeries.ext
  funext i
  let b : ℤ := g.order - 1
  have hb_g : ∀ j < b, g.coeff j = 0 := by
    intro j hj
    apply HahnSeries.coeff_eq_zero_of_lt_order
    dsimp [b] at hj
    omega
  have hb_Lg : ∀ j < b,
      (HahnSeries.single (-1) (1 : LaurentPolynomial H) * g).coeff j = 0 := by
    intro j hj
    rw [HahnSeries.coeff_single_mul]
    have hlt : j - (-1) < g.order := by dsimp [b] at hj; omega
    rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, mul_zero]
  rw [divisorTransform_coeff_from e _ hb_Lg i, divisorOperator_coeff,
    divisorTransform_coeff_from e g hb_g (i + 1),
    divisorTransform_coeff_from e g hb_g i]
  have hL : (∑ j ∈ Finset.Icc b i,
      divisorTransformCoeff e j i *
        (HahnSeries.single (-1) (1 : LaurentPolynomial H) * g).coeff j)
      = ∑ j ∈ Finset.Icc b i,
          divisorTransformCoeff e j i * g.coeff (j + 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [HahnSeries.coeff_single_mul, one_mul, show j - (-1) = j + 1 by ring]
  have hsum_shift :
      (∑ j ∈ Finset.Icc b i, divisorTransformCoeff e j i * g.coeff (j + 1))
        = ∑ k ∈ Finset.Icc (b + 1) (i + 1),
            divisorTransformCoeff e (k - 1) i * g.coeff k := by
    refine Finset.sum_nbij (s := Finset.Icc b i)
      (t := Finset.Icc (b + 1) (i + 1))
      (f := fun j : ℤ => divisorTransformCoeff e j i * g.coeff (j + 1))
      (g := fun k : ℤ => divisorTransformCoeff e (k - 1) i * g.coeff k)
      (fun j : ℤ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j1 _ j2 _ h
      dsimp only at h
      omega
    · intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      refine ⟨k - 1, ?_, by ring⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j _
      congr 2
      ring
  have hsum_drop (m : ℤ) :
      (∑ k ∈ Finset.Icc g.order (m + 1),
          divisorTransformCoeff e k m * g.coeff k)
        = ∑ k ∈ Finset.Icc g.order m,
            divisorTransformCoeff e k m * g.coeff k := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    · intro k hk hnot
      have hk1 : g.order ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
      have hnotle : ¬ k ≤ m := by
        intro hle
        exact hnot (Finset.mem_Icc.mpr ⟨hk1, hle⟩)
      have hlt : m < k := by omega
      rw [divisorTransformCoeff_eq_zero_of_lt e hlt, zero_mul]
  rw [hL, hsum_shift]
  have hrec :
      (∑ k ∈ Finset.Icc (b + 1) (i + 1),
          divisorTransformCoeff e (k - 1) i * g.coeff k)
        = ∑ k ∈ Finset.Icc (b + 1) (i + 1),
            (divisorTransformCoeff e k (i + 1) +
              (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) *
                divisorTransformCoeff e k i) * g.coeff k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [divisorTransformCoeff_sub_succ e k i]
  rw [hrec]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  have hb1 : b + 1 = g.order := by dsimp [b]; ring
  rw [hb1]
  have hsum_b_order (m : ℤ) :
      (∑ k ∈ Finset.Icc g.order m, divisorTransformCoeff e k m * g.coeff k)
        = ∑ k ∈ Finset.Icc b m, divisorTransformCoeff e k m * g.coeff k := by
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by dsimp [b]; omega, h2⟩
    · intro k hk hnot
      have hk1 : b ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k < g.order := by
        by_contra hge
        push_neg at hge
        exact hnot (Finset.mem_Icc.mpr ⟨hge, (Finset.mem_Icc.mp hk).2⟩)
      rw [HahnSeries.coeff_eq_zero_of_lt_order hk2, mul_zero]
  have hA :
      (∑ k ∈ Finset.Icc g.order (i + 1),
        divisorTransformCoeff e k (i + 1) * g.coeff k)
        = ∑ k ∈ Finset.Icc b (i + 1),
            divisorTransformCoeff e k (i + 1) * g.coeff k :=
    hsum_b_order (i + 1)
  have hB :
      (∑ k ∈ Finset.Icc g.order (i + 1),
        (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) *
          divisorTransformCoeff e k i * g.coeff k)
        = (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) *
            ∑ k ∈ Finset.Icc b i,
              divisorTransformCoeff e k i * g.coeff k := by
    calc (∑ k ∈ Finset.Icc g.order (i + 1),
        (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) *
          divisorTransformCoeff e k i * g.coeff k)
        = ∑ k ∈ Finset.Icc g.order (i + 1),
            (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) *
              (divisorTransformCoeff e k i * g.coeff k) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [mul_assoc]
      _ = (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) *
            ∑ k ∈ Finset.Icc g.order (i + 1),
              divisorTransformCoeff e k i * g.coeff k := by
          rw [Finset.mul_sum]
      _ = (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) *
            ∑ k ∈ Finset.Icc g.order i,
              divisorTransformCoeff e k i * g.coeff k := by
          rw [hsum_drop i]
      _ = ∑ k ∈ Finset.Icc g.order i,
            (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) *
              (divisorTransformCoeff e k i * g.coeff k) := by
          rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.Icc b i,
            (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) *
              (divisorTransformCoeff e k i * g.coeff k) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_b_order i]
      _ = (e - (i : LaurentPolynomial H) * LaurentPolynomial.T 1) *
            ∑ k ∈ Finset.Icc b i,
              divisorTransformCoeff e k i * g.coeff k := by
          rw [Finset.mul_sum]
  rw [hA, hB]

theorem divisorTransform_unique (e : LaurentPolynomial H)
    (G : LaurentSeries (LaurentPolynomial H) → LaurentSeries (LaurentPolynomial H))
    (hadd : ∀ g h, G (g + h) = G g + G h)
    (hright : ∀ (c : LaurentPolynomial H) (g : LaurentSeries (LaurentPolynomial H)),
      G (g * HahnSeries.single (0 : ℤ) c) =
        G g * HahnSeries.single (0 : ℤ) c)
    (hcont : ∀ (i : ℤ) (g h : LaurentSeries (LaurentPolynomial H)),
      (∀ j ≤ i, g.coeff j = h.coeff j) →
        (G g).coeff i = (G h).coeff i)
    (hone : G 1 = 1)
    (hL : ∀ g, G (HahnSeries.single (-1) (1 : LaurentPolynomial H) * g) =
      divisorOperator e (G g)) :
    G = divisorTransform e := by
  let R0 := LaurentPolynomial H
  have hG0 : G 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    have h' := congrArg (fun x : LaurentSeries R0 => x - G 0) h
    simpa using h'.symm
  have hGsum : ∀ {ι : Type} (s : Finset ι) (f : ι → LaurentSeries R0),
      G (∑ x ∈ s, f x) = ∑ x ∈ s, G (f x) := by
    intro ι s f
    induction s using Finset.induction_on with
    | empty => simpa using hG0
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  have hmulL : ∀ (j : ℤ),
      HahnSeries.single (-1) (1 : R0) * HahnSeries.single j (1 : R0) =
        HahnSeries.single (j - 1) (1 : R0) := by
    intro j
    rw [HahnSeries.single_mul_single]
    have harg : (-1 : ℤ) + j = j - 1 := by ring
    rw [harg, mul_one]
  have hpos : ∀ n : ℕ, G (HahnSeries.single (n : ℤ) (1 : R0)) =
      divisorTransform e (HahnSeries.single (n : ℤ) (1 : R0)) := by
    intro n
    induction n with
    | zero =>
        rw [Int.natCast_zero, HahnSeries.single_zero_one, hone, divisorTransform_one]
    | succ n ih =>
        let x := HahnSeries.single ((n + 1 : ℕ) : ℤ) (1 : R0)
        have hLx : HahnSeries.single (-1) (1 : R0) * x =
            HahnSeries.single (n : ℤ) (1 : R0) := by
          dsimp [x]
          rw [HahnSeries.single_mul_single]
          have harg : (-1 : ℤ) + ((n : ℤ) + 1) = (n : ℤ) := by ring
          rw [harg, mul_one]
        have hT : divisorOperator e (G x) =
            divisorOperator e (divisorTransform e x) := by
          calc divisorOperator e (G x)
              = G (HahnSeries.single (-1) (1 : R0) * x) := (hL x).symm
            _ = G (HahnSeries.single (n : ℤ) (1 : R0)) := by rw [hLx]
            _ = divisorTransform e (HahnSeries.single (n : ℤ) (1 : R0)) := ih
            _ = divisorTransform e (HahnSeries.single (-1) (1 : R0) * x) := by rw [hLx]
            _ = divisorOperator e (divisorTransform e x) :=
                divisorTransform_L_mul e x
        have hx := divisorOperator_injective e hT
        simpa [x] using hx
  have hneg : ∀ m : ℕ, G (HahnSeries.single (-(m : ℤ)) (1 : R0)) =
      divisorTransform e (HahnSeries.single (-(m : ℤ)) (1 : R0)) := by
    intro m
    induction m with
    | zero =>
        rw [Int.natCast_zero, neg_zero, HahnSeries.single_zero_one, hone, divisorTransform_one]
    | succ m ih =>
        have hstep : HahnSeries.single (-1) (1 : R0) *
            HahnSeries.single (-(m : ℤ)) (1 : R0) =
            HahnSeries.single (-((m + 1 : ℕ) : ℤ)) (1 : R0) := by
          rw [HahnSeries.single_mul_single]
          have harg : (-1 : ℤ) + (-(m : ℤ)) = -((m + 1 : ℕ) : ℤ) := by
            push_cast; ring
          rw [harg, mul_one]
        calc G (HahnSeries.single (-((m + 1 : ℕ) : ℤ)) (1 : R0))
            = G (HahnSeries.single (-1) (1 : R0) *
                HahnSeries.single (-(m : ℤ)) (1 : R0)) := by rw [hstep]
          _ = divisorOperator e (G (HahnSeries.single (-(m : ℤ)) (1 : R0))) :=
                hL _
          _ = divisorOperator e
                (divisorTransform e (HahnSeries.single (-(m : ℤ)) (1 : R0))) := by rw [ih]
          _ = divisorTransform e (HahnSeries.single (-1) (1 : R0) *
                HahnSeries.single (-(m : ℤ)) (1 : R0)) :=
                (divisorTransform_L_mul e _).symm
          _ = divisorTransform e (HahnSeries.single (-((m + 1 : ℕ) : ℤ)) (1 : R0)) := by
                rw [hstep]
  have hGsingle : ∀ j : ℤ, G (HahnSeries.single j (1 : R0)) =
      divisorTransform e (HahnSeries.single j (1 : R0)) := by
    intro j
    by_cases hj : 0 ≤ j
    · have hcast : j = ((j.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hj).symm
      rw [hcast]
      exact hpos j.toNat
    · have hjneg : j < 0 := lt_of_not_ge hj
      let m : ℕ := (-j).toNat
      have hmcast : (m : ℤ) = -j := Int.toNat_of_nonneg (by omega)
      have hjm : j = -(m : ℤ) := by omega
      rw [hjm]
      exact hneg m
  funext g
  apply HahnSeries.ext
  funext i
  have hFsingle : ∀ j : ℤ,
      (divisorTransform e (HahnSeries.single j (1 : R0))).coeff i =
        divisorTransformCoeff e j i := by
    intro j
    have hb : ∀ k < j, (HahnSeries.single j (1 : R0)).coeff k = 0 := by
      intro k hk
      rw [HahnSeries.coeff_single]
      have hne : k ≠ j := by omega
      simp [hne]
    rw [divisorTransform_coeff_from e _ hb i]
    by_cases hij : j ≤ i
    · rw [Finset.sum_eq_single j]
      · rw [HahnSeries.coeff_single, if_pos rfl, mul_one]
      · intro k hk hne
        rw [HahnSeries.coeff_single]
        have hne' : k ≠ j := hne
        simp [hne']
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨le_refl j, hij⟩) hnot
    · have hlt : i < j := by omega
      have hempty : Finset.Icc j i = ∅ := Finset.Icc_eq_empty (not_le.mpr hlt)
      rw [hempty, Finset.sum_empty, divisorTransformCoeff_eq_zero_of_lt e hlt]
  let s : Finset ℤ := Finset.Icc g.order i
  let h : LaurentSeries R0 := ∑ j ∈ s, HahnSeries.single j (g.coeff j)
  have hcoeff_trunc : ∀ j ≤ i, g.coeff j = h.coeff j := by
    intro j hj
    by_cases hmem : j ∈ s
    · dsimp [h]
      rw [HahnSeries.coeff_sum]
      rw [Finset.sum_eq_single j]
      · simp [HahnSeries.coeff_single]
      · intro k hk hne
        rw [HahnSeries.coeff_single]
        have hne' : j ≠ k := fun h' => hne h'.symm
        rw [if_neg hne']
      · intro hnot
        exact absurd hmem hnot
    · have hjlt : j < g.order := by
        by_contra hge
        push_neg at hge
        exact hmem (Finset.mem_Icc.mpr ⟨hge, hj⟩)
      rw [HahnSeries.coeff_eq_zero_of_lt_order hjlt]
      symm
      dsimp [h]
      rw [HahnSeries.coeff_sum]
      apply Finset.sum_eq_zero
      intro k hk
      have hkj : k ≠ j := by
        intro hjk
        subst hjk
        exact hmem hk
      rw [HahnSeries.coeff_single]
      have hne : j ≠ k := fun h' => hkj h'.symm
      simp [hne]
  have hch : (G g).coeff i = (G h).coeff i := hcont i g h hcoeff_trunc
  have h_eq : h = ∑ j ∈ s,
      HahnSeries.single j (1 : R0) * HahnSeries.single (0 : ℤ) (g.coeff j) := by
    dsimp [h]
    apply Finset.sum_congr rfl
    intro j hj
    rw [HahnSeries.single_mul_single]
    simp
  have hGcoeff : (G h).coeff i =
      ∑ j ∈ s, divisorTransformCoeff e j i * g.coeff j := by
    rw [h_eq, hGsum]
    rw [HahnSeries.coeff_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hright, hGsingle j, HahnSeries.coeff_mul_single_zero, hFsingle j]
  have hb_g : ∀ j < g.order, g.coeff j = 0 := by
    intro j hj
    exact HahnSeries.coeff_eq_zero_of_lt_order hj
  rw [hch, hGcoeff, divisorTransform_coeff_from e g hb_g i]

/-- The expansion of `(L - e + k z)^{-1}` at `L^{-1} = 0`. -/
def divisorTransformPoleExpansion (e : LaurentPolynomial H) (k : ℕ+) :
    LaurentSeries (LaurentPolynomial H) :=
  let c : ℤ → LaurentPolynomial H := fun j : ℤ => if 1 ≤ j then
    (e - ((k : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1) ^
      (j - 1).toNat else 0
  { coeff := c
    isPWO_support' := by
      have hb : BddBelow (Function.support c) :=
        ⟨1, by
          intro j hj
          by_contra h
          have hnot : ¬ (1 : ℤ) ≤ j := by omega
          have hc : c j = 0 := by dsimp only [c]; rw [if_neg hnot]
          exact hj hc⟩
      exact hb.isWF.isPWO }

@[simp] theorem divisorTransformPoleExpansion_coeff (e : LaurentPolynomial H) (k : ℕ+)
    (j : ℤ) :
    (divisorTransformPoleExpansion e k).coeff j =
      if 1 ≤ j then
        (e - ((k : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1) ^
          (j - 1).toNat else 0 := by
  rfl

theorem divisorTransformPoleExpansion_mul (e : LaurentPolynomial H) (k : ℕ+) :
    HahnSeries.single (-1) (1 : LaurentPolynomial H) *
        divisorTransformPoleExpansion e k =
      1 + divisorTransformPoleExpansion e k *
        HahnSeries.single (0 : ℤ)
          (e - ((k : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1) := by
  let c : LaurentPolynomial H :=
    e - ((k : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1
  apply HahnSeries.ext
  funext j
  have h1coeff : (1 : LaurentSeries (LaurentPolynomial H)).coeff j =
      if j = 0 then (1 : LaurentPolynomial H) else 0 := by
    rw [show (1 : LaurentSeries (LaurentPolynomial H)) =
      HahnSeries.single (0 : ℤ) (1 : LaurentPolynomial H) from
      HahnSeries.single_zero_one.symm]
    simp
  rw [HahnSeries.coeff_single_mul, one_mul,
    show j - (-1) = j + 1 by ring,
    divisorTransformPoleExpansion_coeff,
    HahnSeries.coeff_add, h1coeff, HahnSeries.coeff_mul_single_zero,
    divisorTransformPoleExpansion_coeff]
  by_cases hj0 : j = 0
  · subst j
    have hc1 : (1 : ℤ) ≤ (0 : ℤ) + 1 := by norm_num
    have hc0 : ¬ (1 : ℤ) ≤ 0 := by norm_num
    rw [if_pos hc1, if_neg hc0]
    simp
  · have hjne : j ≠ 0 := hj0
    rw [if_neg hjne]
    by_cases hjpos : 1 ≤ j
    · have hc1 : (1 : ℤ) ≤ j + 1 := by omega
      have hto : (j + 1 - 1).toNat = j.toNat := by
        congr 1
        ring
      have htopos : (j - 1).toNat + 1 = j.toNat := by
        have hcast : ((j - 1).toNat : ℤ) = j - 1 :=
          Int.toNat_of_nonneg (by omega)
        have hcast2 : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
        omega
      rw [if_pos hjpos, if_pos hc1, hto, zero_add, ← htopos, pow_succ]
    · have hc1 : ¬ (1 : ℤ) ≤ j + 1 := by omega
      rw [if_neg hjpos, if_neg hc1]
      simp
/-- The explicit Laurent polynomial `F((L - e + k z)^{-1})`, indexed so that
`j` is the coefficient of `S^{-j}`. -/
def divisorTransformPoleNLP (k : ℕ+) : LaurentSeries (LaurentPolynomial H) :=
  let c : ℤ → LaurentPolynomial H := fun j : ℤ =>
    if 1 ≤ j ∧ j ≤ (k.val : ℤ) then
      ((((k.val - 1).descFactorial (j - 1).toNat : ℕ)) : LaurentPolynomial H) *
        (-(LaurentPolynomial.T 1 : LaurentPolynomial H)) ^ (j - 1).toNat
    else 0
  { coeff := c
    isPWO_support' := by
      have hb : BddBelow (Function.support c) :=
        ⟨1, by
          intro j hj
          by_contra h
          have hnot : ¬ (1 : ℤ) ≤ j := by omega
          have hc : c j = 0 := by
            dsimp only [c]
            rw [if_neg (fun hcon => hnot hcon.1)]
          exact hj hc⟩
      exact hb.isWF.isPWO }

@[simp] theorem divisorTransformPoleNLP_coeff (k : ℕ+) (j : ℤ) :
    (divisorTransformPoleNLP (H := H) k).coeff j =
      if 1 ≤ j ∧ j ≤ (k.val : ℤ) then
        (((((k.val - 1).descFactorial (j - 1).toNat : ℕ)) :
          LaurentPolynomial H)) *
          (-(LaurentPolynomial.T 1 : LaurentPolynomial H)) ^ (j - 1).toNat
      else 0 := by
  rfl

theorem divisorTransformPoleNLP_operator (e : LaurentPolynomial H) (k : ℕ+) :
    divisorOperator e (divisorTransformPoleNLP (H := H) k) =
      1 + divisorTransformPoleNLP (H := H) k *
        HahnSeries.single (0 : ℤ)
          (e - ((k : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1) := by
  have hkpos : 1 ≤ k.val := k.property
  let z : LaurentPolynomial H := LaurentPolynomial.T 1
  have hz_comm : ∀ x : LaurentPolynomial H, z * x = x * z := by
    intro x
    exact (LaurentPolynomial.commute_T (1 : ℤ) x).eq
  have hneg_comm : ∀ x : LaurentPolynomial H, (-z) * x = x * (-z) := by
    intro x
    rw [neg_mul, mul_neg, hz_comm x]
  have hpow_comm : ∀ (n : ℕ) (x : LaurentPolynomial H),
      ((-z) ^ n) * x = x * ((-z) ^ n) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
        calc (-z) ^ (n + 1) * x = ((-z) ^ n * (-z)) * x := by rw [pow_succ]
          _ = (-z) ^ n * ((-z) * x) := by rw [mul_assoc]
          _ = (-z) ^ n * (x * (-z)) := by rw [hneg_comm x]
          _ = ((-z) ^ n * x) * (-z) := by rw [← mul_assoc]
          _ = (x * (-z) ^ n) * (-z) := by rw [ih]
          _ = x * ((-z) ^ n * (-z)) := by rw [mul_assoc]
          _ = x * (-z) ^ (n + 1) := by rw [pow_succ]
  have hscalar_comm : ∀ (m n : ℕ) (x : LaurentPolynomial H),
      ((((m : LaurentPolynomial H) * (-z) ^ n)) * x) =
        x * (((m : LaurentPolynomial H) * (-z) ^ n)) := by
    intro m n x
    rw [mul_assoc, hpow_comm n x, ← mul_assoc, Nat.cast_comm m x, mul_assoc]
  have hPcentral : ∀ (j : ℤ) (x : LaurentPolynomial H),
      (divisorTransformPoleNLP (H := H) k).coeff j * x =
        x * (divisorTransformPoleNLP (H := H) k).coeff j := by
    intro j x
    rw [divisorTransformPoleNLP_coeff]
    by_cases hc : 1 ≤ j ∧ j ≤ (k.val : ℤ)
    · rw [if_pos hc]
      exact hscalar_comm _ _ x
    · rw [if_neg hc]
      simp
  have hrecK : ∀ j : ℤ,
      (divisorTransformPoleNLP (H := H) k).coeff (j + 1) =
        (if j = 0 then (1 : LaurentPolynomial H) else 0) +
          ((((j - (k.val : ℤ) : ℤ)) : LaurentPolynomial H) * z) *
            (divisorTransformPoleNLP (H := H) k).coeff j := by
    intro j
    by_cases hj0 : j = 0
    · subst j
      have hP0 : (divisorTransformPoleNLP (H := H) k).coeff 0 = 0 := by
        rw [divisorTransformPoleNLP_coeff]
        rw [if_neg (by omega)]
      have hP1 : (divisorTransformPoleNLP (H := H) k).coeff 1 = 1 := by
        rw [divisorTransformPoleNLP_coeff]
        have hc : (1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ (k.val : ℤ) := by omega
        rw [if_pos hc]
        have hto : ((1 : ℤ) - 1).toNat = 0 := by norm_num
        rw [hto]
        simp
      rw [zero_add, hP1, hP0]
      simp
    · by_cases hjneg : j < 0
      · have hPj : (divisorTransformPoleNLP (H := H) k).coeff j = 0 := by
          rw [divisorTransformPoleNLP_coeff]
          rw [if_neg (by omega)]
        have hPj1 : (divisorTransformPoleNLP (H := H) k).coeff (j + 1) = 0 := by
          rw [divisorTransformPoleNLP_coeff]
          rw [if_neg (by omega)]
        rw [hPj1, hPj, if_neg hj0]
        simp
      · have hjpos : 0 < j := by omega
        let m : ℕ := j.toNat
        have hjm : j = (m : ℤ) := by
          dsimp only [m]
          exact (Int.toNat_of_nonneg (by omega)).symm
        have hm : 1 ≤ m := by
          have hcast : (m : ℤ) = j := by rw [← hjm]
          omega
        rw [hjm]
        let A : LaurentPolynomial H := ((k.val - m : ℕ) : LaurentPolynomial H)
        let D : LaurentPolynomial H :=
          (((k.val - 1).descFactorial (m - 1) : ℕ) : LaurentPolynomial H)
        let P : LaurentPolynomial H := (-z) ^ (m - 1)
        have hDcomm : ∀ x : LaurentPolynomial H, D * x = x * D := by
          intro x
          exact Nat.cast_comm _ x
        have hPcomm : ∀ x : LaurentPolynomial H, P * x = x * P := by
          intro x
          exact hpow_comm (m - 1) x
        by_cases hmk : m < k.val
        · have hP1 : (divisorTransformPoleNLP (H := H) k).coeff ((m : ℤ) + 1) =
              ((((k.val - 1).descFactorial m : ℕ)) : LaurentPolynomial H) *
                (-z) ^ m := by
            rw [divisorTransformPoleNLP_coeff]
            have hc : (1 : ℤ) ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ (k.val : ℤ) := by omega
            rw [if_pos hc]
            have hto : (((m : ℤ) + 1) - 1).toNat = m := by
              have h1 : (m : ℤ) + 1 - 1 = (m : ℤ) := by ring
              rw [h1, Int.toNat_natCast]
            rw [hto]
          have hPj : (divisorTransformPoleNLP (H := H) k).coeff (m : ℤ) = D * P := by
            rw [divisorTransformPoleNLP_coeff]
            have hc : (1 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) ≤ (k.val : ℤ) := by omega
            rw [if_pos hc]
            have hto : ((m : ℤ) - 1).toNat = m - 1 := by
              have h1 : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
              rw [h1, Int.toNat_natCast]
            rw [hto]
          rw [hP1, hPj, if_neg (by omega : (m : ℤ) ≠ 0), zero_add]
          have hdesc : (k.val - 1).descFactorial m =
              (k.val - m) * (k.val - 1).descFactorial (m - 1) := by
            have hmeq : m = (m - 1) + 1 := by omega
            rw [hmeq, Nat.descFactorial_succ]
            congr 1
            omega
          have hcast_desc :
              (((k.val - 1).descFactorial m : ℕ) : LaurentPolynomial H) = A * D := by
            rw [hdesc, Nat.cast_mul]
          have hsubcast :
              ((((m : ℤ) - (k.val : ℤ) : ℤ)) : LaurentPolynomial H) = -A := by
            have h1 : (m : ℤ) - (k.val : ℤ) = -((k.val - m : ℕ) : ℤ) := by omega
            rw [h1, Int.cast_neg, Int.cast_natCast]
          have hpow : (-z) ^ m = P * (-z) := by
            dsimp only [P]
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [pow_succ]
          rw [hcast_desc, hsubcast, hpow]
          have hstep1 : (A * D) * (P * (-z)) = -((A * D) * (P * z)) := by
            rw [mul_neg P z, mul_neg (A * D) (P * z)]
          have hstep2 : -((A * D) * (P * z)) = -((A * D) * (z * P)) := by
            rw [hPcomm z]
          have hstep3 : -((A * D) * (z * P)) = -(A * (D * (z * P))) := by
            rw [mul_assoc A D (z * P)]
          have hstep4 : -(A * (D * (z * P))) = -(A * ((D * z) * P)) := by
            rw [← mul_assoc D z P]
          have hstep5 : -(A * ((D * z) * P)) = -(A * ((z * D) * P)) := by
            rw [hDcomm z]
          have hstep6 : -(A * ((z * D) * P)) = -(A * (z * (D * P))) := by
            rw [mul_assoc z D P]
          have hstep7 : -(A * (z * (D * P))) = (-A) * z * (D * P) := by
            rw [neg_mul, neg_mul, mul_assoc]
          exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans
            (hstep5.trans (hstep6.trans hstep7)))))
        · by_cases hmeq : m = k.val
          · rw [hmeq]
            have hPnext : (divisorTransformPoleNLP (H := H) k).coeff
                ((k.val : ℤ) + 1) = 0 := by
              rw [divisorTransformPoleNLP_coeff]
              rw [if_neg (by omega)]
            have hfactor :
                ((((k.val : ℤ) - (k.val : ℤ) : ℤ)) : LaurentPolynomial H) = 0 := by
              rw [sub_self, Int.cast_zero]
            rw [hPnext, hfactor, if_neg (by omega : (k.val : ℤ) ≠ 0)]
            simp
          · have hgt : k.val < m := by omega
            have hPnext : (divisorTransformPoleNLP (H := H) k).coeff ((m : ℤ) + 1) = 0 := by
              rw [divisorTransformPoleNLP_coeff]
              rw [if_neg (by omega)]
            have hPj0 : (divisorTransformPoleNLP (H := H) k).coeff (m : ℤ) = 0 := by
              rw [divisorTransformPoleNLP_coeff]
              rw [if_neg (by omega)]
            rw [hPnext, hPj0, if_neg (by omega : (m : ℤ) ≠ 0)]
            simp
  apply HahnSeries.ext
  funext j
  rw [divisorOperator_coeff, HahnSeries.coeff_add, HahnSeries.coeff_mul_single_zero]
  have h1coeff : (1 : LaurentSeries (LaurentPolynomial H)).coeff j =
      if j = 0 then (1 : LaurentPolynomial H) else 0 := by
    rw [show (1 : LaurentSeries (LaurentPolynomial H)) =
      HahnSeries.single (0 : ℤ) (1 : LaurentPolynomial H) from
      HahnSeries.single_zero_one.symm]
    simp
  rw [h1coeff]
  change (divisorTransformPoleNLP (H := H) k).coeff (j + 1) +
      (e - (j : LaurentPolynomial H) * LaurentPolynomial.T 1) *
        (divisorTransformPoleNLP (H := H) k).coeff j
    = (if j = 0 then (1 : LaurentPolynomial H) else 0) +
        (divisorTransformPoleNLP (H := H) k).coeff j *
          (e - ((k.val : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1)
  rw [hrecK j]
  rw [hPcentral j (e - ((k.val : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1)]
  rw [add_assoc, ← add_mul]
  have hAB : ((((j - (k.val : ℤ) : ℤ)) : LaurentPolynomial H) * z) +
      (e - (j : LaurentPolynomial H) * LaurentPolynomial.T 1)
      = e - ((k.val : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1 := by
    have hzT : z = LaurentPolynomial.T 1 := rfl
    rw [hzT, Int.cast_sub, Int.cast_natCast]
    noncomm_ring
  rw [hAB]
theorem divisorTransform_poleExpansion (e : LaurentPolynomial H) (k : ℕ+) :
    divisorTransform e (divisorTransformPoleExpansion e k) =
      divisorTransformPoleNLP (H := H) k := by
  let c : LaurentPolynomial H :=
    e - ((k : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1
  let hser : LaurentSeries (LaurentPolynomial H) :=
    divisorTransform e (divisorTransformPoleExpansion e k)
  let kser : LaurentSeries (LaurentPolynomial H) :=
    divisorTransformPoleNLP (H := H) k
  have hH : divisorOperator e hser =
      1 + hser * HahnSeries.single (0 : ℤ) c := by
    have h := congrArg (fun x => divisorTransform e x)
      (divisorTransformPoleExpansion_mul e k)
    rw [divisorTransform_L_mul, divisorTransform_add, divisorTransform_one,
      divisorTransform_mul_const] at h
    simpa [hser, c] using h
  have hK : divisorOperator e kser =
      1 + kser * HahnSeries.single (0 : ℤ) c := by
    have h := divisorTransformPoleNLP_operator e k
    simpa [kser, c] using h
  have hTsub : divisorOperator e (hser - kser) =
      divisorOperator e hser - divisorOperator e kser := by
    apply HahnSeries.ext
    funext j
    simp only [divisorOperator_coeff, HahnSeries.coeff_sub, mul_sub]
    abel
  have hright_sub : (hser - kser) * HahnSeries.single (0 : ℤ) c =
      hser * HahnSeries.single (0 : ℤ) c -
        kser * HahnSeries.single (0 : ℤ) c := by
    apply HahnSeries.ext
    funext j
    rw [HahnSeries.coeff_mul_single_zero, HahnSeries.coeff_sub,
      HahnSeries.coeff_sub, HahnSeries.coeff_mul_single_zero,
      HahnSeries.coeff_mul_single_zero, sub_mul]
  have hD : divisorOperator e (hser - kser) =
      (hser - kser) * HahnSeries.single (0 : ℤ) c := by
    rw [hTsub, hright_sub, hH, hK]
    abel
  have hHK : hser = kser := by
    by_contra hne
    let dser : LaurentSeries (LaurentPolynomial H) := hser - kser
    have hDne : dser ≠ 0 := sub_ne_zero.mpr hne
    let i0 : ℤ := dser.order
    have hDcoeff : dser.coeff i0 ≠ 0 := by
      intro h0
      exact hDne ((HahnSeries.coeff_order_eq_zero (x := dser)).mp h0)
    have hDprev : dser.coeff (i0 - 1) = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      omega
    have hc := congrArg
      (fun x : LaurentSeries (LaurentPolynomial H) => x.coeff (i0 - 1)) hD
    rw [divisorOperator_coeff, HahnSeries.coeff_mul_single_zero] at hc
    have hstep : i0 - 1 + 1 = i0 := by ring
    rw [hstep, hDprev, mul_zero, zero_mul, add_zero] at hc
    exact hDcoeff hc
  simpa [hser, kser] using hHK
/-- The partial-fraction expansion of `p(L) + Σ a_k (L - e + k z)^{-1}` at
`L^{-1} = 0`. -/
def divisorTransformPartialFractionExpansion (e : LaurentPolynomial H)
    (p : Polynomial (LaurentPolynomial H))
    (a : ℕ+ →₀ LaurentPolynomial H) :
    LaurentSeries (LaurentPolynomial H) :=
  (∑ m ∈ p.support, HahnSeries.single (-(m : ℤ)) (p.coeff m)) +
    ∑ k ∈ a.support,
      divisorTransformPoleExpansion e k * HahnSeries.single (0 : ℤ) (a k)

/-- The Laurent polynomial which is the transform of the partial fraction
expansion. Its coefficients are indexed so that `j` is the coefficient of
`S^{-j}`. -/
def divisorTransformNLP (e : LaurentPolynomial H)
    (p : Polynomial (LaurentPolynomial H))
    (a : ℕ+ →₀ LaurentPolynomial H) : LaurentPolynomial (LaurentPolynomial H) :=
  (∑ m ∈ p.support, ∑ k ∈ Finset.range (m + 1),
      AddMonoidAlgebra.single (-(k : ℤ))
        (divisorTransformPosCoeff e m k * p.coeff m)) +
    ∑ k ∈ a.support, ∑ i ∈ Finset.range k.val,
      AddMonoidAlgebra.single ((i + 1 : ℕ) : ℤ)
        (((((k.val - 1).descFactorial i : ℕ) :
            LaurentPolynomial H) *
          (-(LaurentPolynomial.T 1 : LaurentPolynomial H)) ^ i) * a k)
theorem divisorTransform_partialFraction (e : LaurentPolynomial H)
    (p : Polynomial (LaurentPolynomial H))
    (a : ℕ+ →₀ LaurentPolynomial H) :
    divisorTransform e (divisorTransformPartialFractionExpansion e p a) =
      HahnSeries.ofFinsupp (divisorTransformNLP e p a).coeff := by
  let R0 := LaurentPolynomial H
  have hpoly :
      divisorTransform e (∑ m ∈ p.support,
          HahnSeries.single (-(m : ℤ)) (p.coeff m))
        = ∑ m ∈ p.support, ∑ k ∈ Finset.range (m + 1),
            HahnSeries.single (-(k : ℤ))
              (divisorTransformPosCoeff e m k * p.coeff m) := by
    rw [divisorTransform_finset_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hsingle : HahnSeries.single (-(m : ℤ)) (p.coeff m) =
        HahnSeries.single (-(m : ℤ)) (1 : R0) *
          HahnSeries.single (0 : ℤ) (p.coeff m) := by
      rw [HahnSeries.single_mul_single]
      simp
    rw [hsingle, divisorTransform_mul_const, divisorTransform_monomial,
      divisorTransformMonomial, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [HahnSeries.single_mul_single]
    simp
  have hpole :
      divisorTransform e (∑ k ∈ a.support,
          divisorTransformPoleExpansion e k * HahnSeries.single (0 : ℤ) (a k))
        = ∑ k ∈ a.support, ∑ i ∈ Finset.range k.val,
            HahnSeries.single ((i + 1 : ℕ) : ℤ)
              (((((k.val - 1).descFactorial i : ℕ) : R0) *
                (-(LaurentPolynomial.T 1 : R0)) ^ i) * a k) := by
    rw [divisorTransform_finset_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [divisorTransform_mul_const, divisorTransform_poleExpansion]
    apply HahnSeries.ext
    funext j
    rw [HahnSeries.coeff_mul_single_zero, divisorTransformPoleNLP_coeff,
      HahnSeries.coeff_sum]
    by_cases hcond : 1 ≤ j ∧ j ≤ (k.val : ℤ)
    · rw [if_pos hcond]
      let i : ℕ := (j - 1).toNat
      have hto : (i : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
      have hi : i ∈ Finset.range k.val := by
        rw [Finset.mem_range]
        omega
      have hjeq : j = ((i + 1 : ℕ) : ℤ) := by
        push_cast
        omega
      rw [Finset.sum_eq_single i]
      · rw [HahnSeries.coeff_single, if_pos hjeq]
      · intro i' hi' hne
        rw [HahnSeries.coeff_single]
        have hne' : j ≠ ((i' + 1 : ℕ) : ℤ) := by
          intro heq
          apply hne
          have h1 : ((i' + 1 : ℕ) : ℤ) = ((i + 1 : ℕ) : ℤ) := by
            rw [← heq, hjeq]
          have h2 : i' + 1 = i + 1 := by exact_mod_cast h1
          omega
        rw [if_neg hne']
      · intro hnot
        exact absurd hi hnot
    · rw [if_neg hcond, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      rw [HahnSeries.coeff_single]
      have hne : j ≠ ((i + 1 : ℕ) : ℤ) := by
        intro heq
        apply hcond
        have hi' : i < k.val := Finset.mem_range.mp hi
        constructor <;> omega
      rw [if_neg hne]
  let polySeries : LaurentSeries R0 :=
    ∑ m ∈ p.support, ∑ k ∈ Finset.range (m + 1),
      HahnSeries.single (-(k : ℤ))
        (divisorTransformPosCoeff e m k * p.coeff m)
  let poleSeries : LaurentSeries R0 :=
    ∑ k ∈ a.support, ∑ i ∈ Finset.range k.val,
      HahnSeries.single ((i + 1 : ℕ) : ℤ)
        (((((k.val - 1).descFactorial i : ℕ) : R0) *
          (-(LaurentPolynomial.T 1 : R0)) ^ i) * a k)
  have hof_add : ∀ f g : LaurentPolynomial R0,
      HahnSeries.ofFinsupp (f + g).coeff =
        HahnSeries.ofFinsupp f.coeff + HahnSeries.ofFinsupp g.coeff := by
    intro f g
    apply HahnSeries.ext
    funext j
    rw [HahnSeries.coeff_add, HahnSeries.coeff_ofFinsupp,
      HahnSeries.coeff_ofFinsupp, HahnSeries.coeff_ofFinsupp,
      AddMonoidAlgebra.coeff_add]
    simp
  have hof_zero : HahnSeries.ofFinsupp (0 : LaurentPolynomial R0).coeff = 0 := by
    apply HahnSeries.ext
    funext j
    simp [HahnSeries.coeff_ofFinsupp]
  have hof_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → LaurentPolynomial R0),
      HahnSeries.ofFinsupp (∑ x ∈ s, f x).coeff =
        ∑ x ∈ s, HahnSeries.ofFinsupp (f x).coeff := by
    intro ι s f
    induction s using Finset.induction_on with
    | empty => simpa using hof_zero
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hof_add, ih]
  have hof_single : ∀ (j : ℤ) (c : R0),
      HahnSeries.ofFinsupp
          (AddMonoidAlgebra.single j c : LaurentPolynomial R0).coeff =
        HahnSeries.single j c := by
    intro j c
    apply HahnSeries.ext
    funext i
    rw [HahnSeries.coeff_ofFinsupp, AddMonoidAlgebra.coeff_single_apply,
      HahnSeries.coeff_single]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := fun hh => h hh.symm
      simp [h, h']
  have hNLP : HahnSeries.ofFinsupp (divisorTransformNLP e p a).coeff =
      polySeries + poleSeries := by
    rw [divisorTransformNLP, hof_add, hof_sum, hof_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro m hm
      rw [hof_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hof_single]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [hof_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hof_single]
  rw [divisorTransformPartialFractionExpansion, divisorTransform_add]
  change divisorTransform e (∑ m ∈ p.support,
      HahnSeries.single (-(m : ℤ)) (p.coeff m)) +
    divisorTransform e (∑ k ∈ a.support,
      divisorTransformPoleExpansion e k * HahnSeries.single (0 : ℤ) (a k)) = _
  rw [hpoly, hpole]
  change polySeries + poleSeries =
    HahnSeries.ofFinsupp (divisorTransformNLP e p a).coeff
  exact hNLP.symm
/-- The coefficient ring `H*(F;ℂ)[z,z⁻¹]` for the ordinary modes. -/
abbrev OrdinaryModeRing (F : Type) [TopologicalSpace F] : Type :=
  LaurentPolynomial (OrdinaryCohomologyRing F ℂ)

section Mode

variable (F : Type) [TopologicalSpace F]

/-- The weight of the coefficient at `S^{-(n+j)}` in the `n`-th discrete mode. -/
def divisorModeWeight (n j : ℤ) : OrdinaryModeRing F :=
  if 0 ≤ n + j then
    algebraMap ℂ (OrdinaryModeRing F)
        (((n + j).toNat.factorial : ℕ) : ℂ)⁻¹ *
      (LaurentPolynomial.T (-(n + j)) : OrdinaryModeRing F)
  else 0

theorem divisorModeWeight_comm (n j : ℤ) (x : OrdinaryModeRing F) :
    divisorModeWeight F n j * x = x * divisorModeWeight F n j := by
  rw [divisorModeWeight]
  split_ifs with h
  · have hT : (LaurentPolynomial.T (-(n + j)) : OrdinaryModeRing F) * x =
        x * (LaurentPolynomial.T (-(n + j)) : OrdinaryModeRing F) :=
      (LaurentPolynomial.commute_T (-(n + j)) x).eq
    have hAlg : algebraMap ℂ (OrdinaryModeRing F)
          (((n + j).toNat.factorial : ℕ) : ℂ)⁻¹ * x =
        x * algebraMap ℂ (OrdinaryModeRing F)
          (((n + j).toNat.factorial : ℕ) : ℂ)⁻¹ :=
      Algebra.commutes _ x
    rw [mul_assoc, hT, ← mul_assoc, hAlg, mul_assoc]
  · simp

theorem divisorModeWeight_pred (n j : ℤ) (h : 0 ≤ n + j) :
    divisorModeWeight F n (j - 1) =
      (((n + j : ℤ) : OrdinaryModeRing F) *
        (LaurentPolynomial.T (1 : ℤ) : OrdinaryModeRing F)) *
        divisorModeWeight F n j := by
  rw [divisorModeWeight, divisorModeWeight]
  by_cases hzero : n + j = 0
  · have hneg : ¬ (0 : ℤ) ≤ n + (j - 1) := by omega
    rw [if_neg hneg, if_pos h, hzero, Int.cast_zero, zero_mul, zero_mul]
  · have hprev : 0 ≤ n + (j - 1) := by omega
    rw [if_pos hprev, if_pos h]
    let N : ℕ := (n + j).toNat
    have hN : (N : ℤ) = n + j := Int.toNat_of_nonneg h
    have hNto : (n + j).toNat = N := rfl
    have hNpos : 1 ≤ N := by omega
    have hargprev : n + (j - 1) = ((N - 1 : ℕ) : ℤ) := by omega
    have hto_prev : (n + (j - 1)).toNat = N - 1 := by
      rw [hargprev, Int.toNat_natCast]
    have harg1 : -(n + (j - 1)) = -(N : ℤ) + 1 := by omega
    have harg2 : -(n + j) = -(N : ℤ) := by omega
    have hcastN : ((n + j : ℤ) : OrdinaryModeRing F) =
        algebraMap ℂ (OrdinaryModeRing F) (N : ℂ) := by
      rw [← hN, Int.cast_natCast]
      exact (map_natCast (algebraMap ℂ (OrdinaryModeRing F)) N).symm
    rw [hNto, hto_prev, harg1, harg2, hcastN,
      LaurentPolynomial.T_add (-(N : ℤ)) 1]
    have hfac : ((N : ℂ) * (((N.factorial : ℕ) : ℂ))⁻¹) =
        ((((N - 1).factorial : ℕ) : ℂ))⁻¹ := by
      have hNs : ((N - 1) + 1 = N) := by omega
      have hfact : ((N.factorial : ℕ) : ℂ) =
          (N : ℂ) * (((N - 1).factorial : ℕ) : ℂ) := by
        rw [← hNs, Nat.factorial_succ]
        norm_cast
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hNpos)
      have hfne : ((((N - 1).factorial : ℕ) : ℂ)) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (N - 1)
      rw [hfact]
      field_simp
    let aN : OrdinaryModeRing F :=
      algebraMap ℂ (OrdinaryModeRing F) (N : ℂ)
    let ainv : OrdinaryModeRing F :=
      algebraMap ℂ (OrdinaryModeRing F) (((N.factorial : ℕ) : ℂ))⁻¹
    let a1 : OrdinaryModeRing F :=
      algebraMap ℂ (OrdinaryModeRing F) ((((N - 1).factorial : ℕ) : ℂ))⁻¹
    let T1b : OrdinaryModeRing F := LaurentPolynomial.T (1 : ℤ)
    let Tneg : OrdinaryModeRing F := LaurentPolynomial.T (-(N : ℤ))
    change a1 * (Tneg * T1b) = (aN * T1b) * (ainv * Tneg)
    have hcombine : aN * ainv = a1 := by
      dsimp only [aN, ainv, a1]
      rw [← map_mul, hfac]
    have hcommT : Tneg * T1b = T1b * Tneg := by
      dsimp only [Tneg, T1b]
      exact (LaurentPolynomial.commute_T (-(N : ℤ)) (LaurentPolynomial.T (1 : ℤ))).eq
    have hswap : ainv * T1b = T1b * ainv := by
      dsimp only [T1b, ainv]
      exact Algebra.commutes (((N.factorial : ℕ) : ℂ))⁻¹
        (LaurentPolynomial.T (1 : ℤ) : OrdinaryModeRing F)
    calc a1 * (Tneg * T1b)
        = a1 * (T1b * Tneg) := by rw [hcommT]
      _ = (aN * ainv) * (T1b * Tneg) := by rw [hcombine]
      _ = aN * (ainv * (T1b * Tneg)) := by noncomm_ring
      _ = aN * ((ainv * T1b) * Tneg) := by rw [← mul_assoc ainv T1b Tneg]
      _ = aN * ((T1b * ainv) * Tneg) := by rw [hswap]
      _ = (aN * T1b) * (ainv * Tneg) := by noncomm_ring
/-- The discrete-mode functional on a Laurent polynomial: coefficient `j`
gets weight `(n+j)!^{-1} z^{-(n+j)}` when `n+j ≥ 0`. -/
def divisorModeSum (f : LaurentPolynomial (OrdinaryModeRing F)) (n : ℤ) :
    OrdinaryModeRing F :=
  Finsupp.sum f.coeff (fun j c => divisorModeWeight F n j * c)

theorem divisorModeSum_zero (n : ℤ) :
    divisorModeSum F 0 n = 0 := by
  simp [divisorModeSum]

theorem divisorModeSum_add (f g : LaurentPolynomial (OrdinaryModeRing F)) (n : ℤ) :
    divisorModeSum F (f + g) n =
      divisorModeSum F f n + divisorModeSum F g n := by
  rw [divisorModeSum, divisorModeSum, divisorModeSum]
  have hc : (f + g).coeff = f.coeff + g.coeff := AddMonoidAlgebra.coeff_add f g
  rw [hc]
  refine Finsupp.sum_add_index' ?_ ?_
  · intro j
    simp [mul_zero]
  · intro j b1 b2
    rw [mul_add]

theorem divisorModeSum_finset_sum {ι : Type} (s : Finset ι)
    (f : ι → LaurentPolynomial (OrdinaryModeRing F)) (n : ℤ) :
    divisorModeSum F (∑ x ∈ s, f x) n =
      ∑ x ∈ s, divisorModeSum F (f x) n := by
  induction s using Finset.induction_on with
  | empty => simp [divisorModeSum_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, divisorModeSum_add, ih]

theorem divisorModeSum_single (j : ℤ) (c : OrdinaryModeRing F) (n : ℤ) :
    divisorModeSum F (AddMonoidAlgebra.single j c) n =
      divisorModeWeight F n j * c := by
  rw [divisorModeSum]
  change Finsupp.sum (Finsupp.single j c) (fun j c => divisorModeWeight F n j * c) = _
  rw [Finsupp.sum_single_index (by simp [mul_zero])]

theorem divisorModeSum_mul_single (f : LaurentPolynomial (OrdinaryModeRing F))
    (c : OrdinaryModeRing F) (n : ℤ) :
    divisorModeSum F (f * AddMonoidAlgebra.single (0 : ℤ) c) n =
      divisorModeSum F f n * c := by
  rw [divisorModeSum, divisorModeSum, Finsupp.sum, Finsupp.sum]
  have hsub : (f * AddMonoidAlgebra.single (0 : ℤ) c).coeff.support ⊆
      f.coeff.support := by
    intro a ha
    have hne : (f * AddMonoidAlgebra.single (0 : ℤ) c).coeff a ≠ 0 :=
      Finsupp.mem_support_iff.mp ha
    rw [AddMonoidAlgebra.coeff_mul_single_zero] at hne
    exact Finsupp.mem_support_iff.mpr (fun h => hne (by rw [h, zero_mul]))
  have hL_eq :
      (∑ a ∈ (f * AddMonoidAlgebra.single (0 : ℤ) c).coeff.support,
          divisorModeWeight F n a *
            (f * AddMonoidAlgebra.single (0 : ℤ) c).coeff a) =
        ∑ a ∈ f.coeff.support,
          divisorModeWeight F n a *
            (f * AddMonoidAlgebra.single (0 : ℤ) c).coeff a := by
    refine Finset.sum_subset hsub ?_
    intro a ha hnot
    have hzero : (f * AddMonoidAlgebra.single (0 : ℤ) c).coeff a = 0 := by
      by_contra hc
      exact hnot (Finsupp.mem_support_iff.mpr hc)
    rw [hzero, mul_zero]
  rw [hL_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [AddMonoidAlgebra.coeff_mul_single_zero, mul_assoc]

/-- The first-order operator `e + S + z S d/dS` on Laurent polynomials
indexed by powers of `S^{-1}`. -/
def divisorModeOperator (e : OrdinaryModeRing F)
    (f : LaurentPolynomial (OrdinaryModeRing F)) :
    LaurentPolynomial (OrdinaryModeRing F) :=
  let z : OrdinaryModeRing F := LaurentPolynomial.T 1
  let s : Finset ℤ :=
    (f.coeff.support.image (fun j : ℤ => j - 1)) ∪ f.coeff.support
  let g : ℤ → OrdinaryModeRing F := fun i : ℤ =>
    f.coeff (i + 1) + (e - (i : OrdinaryModeRing F) * z) * f.coeff i
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset s g (by
    intro i hi
    by_contra hs
    have h1 : i + 1 ∉ f.coeff.support := by
      intro hmem
      exact hs (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i + 1, hmem, by ring⟩))
    have h2 : i ∉ f.coeff.support := by
      intro hmem
      exact hs (Finset.mem_union_right _ hmem)
    have hz1 : f.coeff (i + 1) = 0 := by
      by_contra hc
      exact h1 (Finsupp.mem_support_iff.mpr hc)
    have hz2 : f.coeff i = 0 := by
      by_contra hc
      exact h2 (Finsupp.mem_support_iff.mpr hc)
    apply hi
    dsimp only [g]
    rw [hz1, hz2, mul_zero, add_zero]))

@[simp] theorem divisorModeOperator_coeff (e : OrdinaryModeRing F)
    (f : LaurentPolynomial (OrdinaryModeRing F)) (i : ℤ) :
    (divisorModeOperator F e f).coeff i =
      f.coeff (i + 1) +
        (e - (i : OrdinaryModeRing F) *
          (LaurentPolynomial.T 1 : OrdinaryModeRing F)) * f.coeff i := by
  rw [divisorModeOperator]
  dsimp only
  rw [Finsupp.onFinset_apply]
theorem divisorModeSum_modeOperator (e : OrdinaryModeRing F)
    (f : LaurentPolynomial (OrdinaryModeRing F)) (n : ℤ) :
    divisorModeSum F (divisorModeOperator F e f) n =
      (e + (n : OrdinaryModeRing F) * (LaurentPolynomial.T 1 : OrdinaryModeRing F)) *
        divisorModeSum F f n := by
  let z : OrdinaryModeRing F := LaurentPolynomial.T 1
  let g : ℤ → OrdinaryModeRing F := fun i : ℤ =>
    f.coeff (i + 1) + (e - (i : OrdinaryModeRing F) * z) * f.coeff i
  let s : Finset ℤ :=
    (f.coeff.support.image (fun j : ℤ => j - 1)) ∪ f.coeff.support
  have hf_supp : ∀ i : ℤ, g i ≠ 0 → i ∈ s := by
    intro i hi
    by_contra hs
    have h1 : i + 1 ∉ f.coeff.support := by
      intro hmem
      exact hs (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i + 1, hmem, by ring⟩))
    have h2 : i ∉ f.coeff.support := by
      intro hmem
      exact hs (Finset.mem_union_right _ hmem)
    have hz1 : f.coeff (i + 1) = 0 := by
      by_contra hc
      exact h1 (Finsupp.mem_support_iff.mpr hc)
    have hz2 : f.coeff i = 0 := by
      by_contra hc
      exact h2 (Finsupp.mem_support_iff.mpr hc)
    apply hi
    dsimp only [g]
    rw [hz1, hz2, mul_zero, add_zero]
  have hcoeff_eq : (divisorModeOperator F e f).coeff =
      Finsupp.onFinset s g hf_supp := by
    rw [divisorModeOperator]
  rw [divisorModeSum, hcoeff_eq]
  rw [Finsupp.onFinset_sum hf_supp (by intro j; simp [mul_zero])]
  calc
    (∑ a ∈ s, divisorModeWeight F n a * g a)
        = ∑ a ∈ s, (divisorModeWeight F n a * f.coeff (a + 1) +
            divisorModeWeight F n a *
              ((e - (a : OrdinaryModeRing F) * z) * f.coeff a)) := by
          apply Finset.sum_congr rfl
          intro a ha
          dsimp only [g]
          rw [mul_add]
    _ = (∑ a ∈ s, divisorModeWeight F n a * f.coeff (a + 1)) +
          ∑ a ∈ s, divisorModeWeight F n a *
            ((e - (a : OrdinaryModeRing F) * z) * f.coeff a) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ j ∈ f.coeff.support,
            divisorModeWeight F n (j - 1) * f.coeff j) +
          ∑ j ∈ f.coeff.support,
            ((e - (j : OrdinaryModeRing F) * z) * divisorModeWeight F n j) *
              f.coeff j := by
          congr 1
          · have hsubA : f.coeff.support.image (fun j : ℤ => j - 1) ⊆ s :=
              Finset.subset_union_left
            have hzeroA : ∀ a ∈ s,
                a ∉ f.coeff.support.image (fun j : ℤ => j - 1) →
                divisorModeWeight F n a * f.coeff (a + 1) = 0 := by
              intro a ha hnot
              have hcoeff0 : f.coeff (a + 1) = 0 := by
                by_contra hc
                exact hnot (Finset.mem_image.mpr
                  ⟨a + 1, Finsupp.mem_support_iff.mpr hc, by ring⟩)
              rw [hcoeff0, mul_zero]
            have hAeq := Finset.sum_subset hsubA hzeroA
            rw [← hAeq]
            rw [Finset.sum_image (s := f.coeff.support)
              (g := fun j : ℤ => j - 1)
              (f := fun a : ℤ => divisorModeWeight F n a * f.coeff (a + 1))
              (by intro x hx y hy hxy; dsimp only at hxy; omega)]
            apply Finset.sum_congr rfl
            intro j hj
            rw [show j - 1 + 1 = j by ring]
          · have hsubB : f.coeff.support ⊆ s := Finset.subset_union_right
            have hzeroB : ∀ a ∈ s, a ∉ f.coeff.support →
                divisorModeWeight F n a *
                  ((e - (a : OrdinaryModeRing F) * z) * f.coeff a) = 0 := by
              intro a ha hnot
              have h0 : f.coeff a = 0 := by
                by_contra hc
                exact hnot (Finsupp.mem_support_iff.mpr hc)
              rw [h0, mul_zero, mul_zero]
            have hBeq := Finset.sum_subset hsubB hzeroB
            rw [← hBeq]
            apply Finset.sum_congr rfl
            intro j hj
            rw [← mul_assoc,
              divisorModeWeight_comm F n j (e - (j : OrdinaryModeRing F) * z)]
    _ = ∑ j ∈ f.coeff.support,
          ((e + (n : OrdinaryModeRing F) * z) *
            (divisorModeWeight F n j * f.coeff j)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hnj : 0 ≤ n + j
          · have hscalar :
                (((n + j : ℤ) : OrdinaryModeRing F) * z) +
                  (e - (j : OrdinaryModeRing F) * z) =
                  e + (n : OrdinaryModeRing F) * z := by
              rw [Int.cast_add]
              noncomm_ring
            have hwp := divisorModeWeight_pred F n j hnj
            calc divisorModeWeight F n (j - 1) * f.coeff j +
                  ((e - (j : OrdinaryModeRing F) * z) *
                    divisorModeWeight F n j) * f.coeff j
                = (divisorModeWeight F n (j - 1) +
                    (e - (j : OrdinaryModeRing F) * z) *
                      divisorModeWeight F n j) * f.coeff j := by
                  rw [add_mul]
              _ = ((((n + j : ℤ) : OrdinaryModeRing F) * z) *
                      divisorModeWeight F n j +
                    (e - (j : OrdinaryModeRing F) * z) *
                      divisorModeWeight F n j) * f.coeff j := by
                  rw [hwp]
              _ = ((e + (n : OrdinaryModeRing F) * z) *
                    divisorModeWeight F n j) * f.coeff j := by
                  rw [← add_mul, hscalar]
              _ = (e + (n : OrdinaryModeRing F) * z) *
                    (divisorModeWeight F n j * f.coeff j) := by
                  rw [mul_assoc]
          · have hwj : divisorModeWeight F n j = 0 := by
              rw [divisorModeWeight]
              rw [if_neg hnj]
            have hwprev : divisorModeWeight F n (j - 1) = 0 := by
              rw [divisorModeWeight]
              have hnot : ¬ (0 : ℤ) ≤ n + (j - 1) := by omega
              rw [if_neg hnot]
            rw [hwprev, hwj]
            simp
    _ = (e + (n : OrdinaryModeRing F) * z) * divisorModeSum F f n := by
          rw [divisorModeSum, Finsupp.sum, Finset.mul_sum]
/-- The coefficient sequence of `F(L^m)` in the mode polynomial ring. -/
def divisorModePolyTerm (e : OrdinaryModeRing F) (m : ℕ) :
    LaurentPolynomial (OrdinaryModeRing F) :=
  let g : ℤ → OrdinaryModeRing F := fun i =>
    if i ≤ 0 ∧ -(m : ℤ) ≤ i then divisorTransformPosCoeff e m (-i).toNat else 0
  let s : Finset ℤ := Finset.Icc (-(m : ℤ)) 0
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset s g (by
    intro i hi
    by_contra hs
    have hcond : ¬ (i ≤ 0 ∧ -(m : ℤ) ≤ i) := by
      intro hc
      exact hs (Finset.mem_Icc.mpr ⟨hc.2, hc.1⟩)
    have hz : g i = 0 := by
      dsimp only [g]
      rw [if_neg hcond]
    exact hi hz))

@[simp] theorem divisorModePolyTerm_coeff (e : OrdinaryModeRing F) (m : ℕ) (i : ℤ) :
    (divisorModePolyTerm F e m).coeff i =
      if i ≤ 0 ∧ -(m : ℤ) ≤ i then
        divisorTransformPosCoeff e m (-i).toNat else 0 := by
  rw [divisorModePolyTerm]
  dsimp only
  rw [Finsupp.onFinset_apply]

/-- The coefficient sequence of `F((L - e + k z)^{-1})` for `e = 0`. -/
def divisorModePoleTerm (k : ℕ+) :
    LaurentPolynomial (OrdinaryModeRing F) :=
  let z : OrdinaryModeRing F := LaurentPolynomial.T 1
  let g : ℤ → OrdinaryModeRing F := fun j =>
    if 1 ≤ j ∧ j ≤ (k.val : ℤ) then
      ((((k.val - 1).descFactorial (j - 1).toNat : ℕ)) : OrdinaryModeRing F) *
        (-z) ^ (j - 1).toNat
    else 0
  let s : Finset ℤ := Finset.Icc 1 (k.val : ℤ)
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset s g (by
    intro j hj
    by_contra hs
    have hcond : ¬ (1 ≤ j ∧ j ≤ (k.val : ℤ)) := by
      intro hc
      exact hs (Finset.mem_Icc.mpr hc)
    have hz : g j = 0 := by
      dsimp only [g]
      rw [if_neg hcond]
    exact hj hz))

@[simp] theorem divisorModePoleTerm_coeff (k : ℕ+) (j : ℤ) :
    (divisorModePoleTerm F k).coeff j =
      if 1 ≤ j ∧ j ≤ (k.val : ℤ) then
        ((((k.val - 1).descFactorial (j - 1).toNat : ℕ)) : OrdinaryModeRing F) *
          (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ (j - 1).toNat
      else 0 := by
  rw [divisorModePoleTerm]
  dsimp only
  rw [Finsupp.onFinset_apply]

theorem divisorModePolyTerm_zero (e : OrdinaryModeRing F) :
    divisorModePolyTerm F e 0 = 1 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [divisorModePolyTerm_coeff]
  have h1 : (1 : LaurentPolynomial (OrdinaryModeRing F)).coeff i =
      if i = 0 then (1 : OrdinaryModeRing F) else 0 := by
    rw [show (1 : LaurentPolynomial (OrdinaryModeRing F)) =
      AddMonoidAlgebra.single (0 : ℤ) (1 : OrdinaryModeRing F) from rfl]
    rw [AddMonoidAlgebra.coeff_single_apply]
    simp [eq_comm]
  rw [h1]
  by_cases hi : i = 0
  · subst i
    simp [divisorTransformPosCoeff_zero_zero]
  · have hcond : ¬ (i ≤ 0 ∧ -((0 : ℕ) : ℤ) ≤ i) := by omega
    rw [if_neg hcond, if_neg hi]

theorem divisorModePolyTerm_succ (e : OrdinaryModeRing F) (m : ℕ) :
    divisorModePolyTerm F e (m + 1) =
      divisorModeOperator F e (divisorModePolyTerm F e m) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [divisorModeOperator_coeff]
  change (divisorModePolyTerm F e (m + 1)).coeff j =
    (divisorModePolyTerm F e m).coeff (j + 1) +
      (e - (j : OrdinaryModeRing F) *
        (LaurentPolynomial.T 1 : OrdinaryModeRing F)) *
        (divisorModePolyTerm F e m).coeff j
  rw [divisorModePolyTerm_coeff, divisorModePolyTerm_coeff,
    divisorModePolyTerm_coeff]
  by_cases hj0 : j = 0
  · subst j
    have hc1 : ¬ ((0 : ℤ) + 1 ≤ 0 ∧ -(m : ℤ) ≤ (0 : ℤ) + 1) := by omega
    have hcond : (0 : ℤ) ≤ 0 ∧ -((m + 1 : ℕ) : ℤ) ≤ 0 := by omega
    have hcondm : (0 : ℤ) ≤ 0 ∧ -(m : ℤ) ≤ 0 := by omega
    rw [if_pos hcond, if_neg hc1, if_pos hcondm]
    have hto1 : (-(0 : ℤ)).toNat = 0 := by norm_num
    have hto2 : (-((0 : ℤ) + 1)).toNat = 0 := by norm_num
    have hto3 : (-(0 : ℤ)).toNat = 0 := by norm_num
    simp only [hto1, hto2, hto3]
    rw [divisorTransformPosCoeff_succ_zero]
    simp [Int.cast_zero]
  · by_cases hjpos : 0 < j
    · have h1 : ¬ (j ≤ 0 ∧ -((m + 1 : ℕ) : ℤ) ≤ j) := by omega
      have h2 : ¬ (j + 1 ≤ 0 ∧ -(m : ℤ) ≤ j + 1) := by omega
      have h3 : ¬ (j ≤ 0 ∧ -(m : ℤ) ≤ j) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3]
      simp
    · have hjneg : j < 0 := by omega
      let k : ℕ := (-j).toNat
      have hk : (k : ℤ) = -j := Int.toNat_of_nonneg (by omega)
      have hkpos : 1 ≤ k := by omega
      have hjeq : j = -(k : ℤ) := by omega
      rw [hjeq]
      have hto_lhs : (-(-(k : ℤ))).toNat = k := by simp
      have hto1 : (-(-(k : ℤ) + 1)).toNat = k - 1 := by
        have h1 : -( -(k : ℤ) + 1) = (k : ℤ) - 1 := by ring
        rw [h1]
        have h2 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
        rw [h2, Int.toNat_natCast]
      have hto2 : (-(-(k : ℤ))).toNat = k := by simp
      by_cases hkm : k ≤ m
      · have hcL : -(k : ℤ) ≤ 0 ∧ -((m + 1 : ℕ) : ℤ) ≤ -(k : ℤ) := by omega
        have hc1 : -(k : ℤ) + 1 ≤ 0 ∧ -(m : ℤ) ≤ -(k : ℤ) + 1 := by omega
        have hc2 : -(k : ℤ) ≤ 0 ∧ -(m : ℤ) ≤ -(k : ℤ) := by omega
        have hjeq2 : -(k : ℤ) + 1 = -((k - 1 : ℕ) : ℤ) := by
          have h : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
          omega
        rw [if_pos hcL, if_pos hc1, if_pos hc2]
        have hto_rhs1 : (-(-(k : ℤ) + 1)).toNat = k - 1 := by
          have h1 : -( -(k : ℤ) + 1) = (k : ℤ) - 1 := by ring
          rw [h1]
          have h2 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
          rw [h2, Int.toNat_natCast]
        rw [show (-(-(k : ℤ))).toNat = k by simp,
          show (-(-(k : ℤ) + 1)).toNat = k - 1 by
            have h1 : -( -(k : ℤ) + 1) = (k : ℤ) - 1 := by ring
            rw [h1]
            have h2 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
            rw [h2, Int.toNat_natCast]]
        -- scalar rewrite
        have hscalar : (e - ((-(k : ℤ) : ℤ) : OrdinaryModeRing F) *
              (LaurentPolynomial.T 1 : OrdinaryModeRing F)) =
            e + (k : OrdinaryModeRing F) * (LaurentPolynomial.T 1 : OrdinaryModeRing F) := by
          have hnegcast : ((-(k : ℤ) : ℤ) : OrdinaryModeRing F) =
              -((k : OrdinaryModeRing F)) := by
            rw [Int.cast_neg, Int.cast_natCast]
          have hmulneg : (-((k : OrdinaryModeRing F))) *
                (LaurentPolynomial.T 1 : OrdinaryModeRing F) =
              -(((k : OrdinaryModeRing F)) *
                (LaurentPolynomial.T 1 : OrdinaryModeRing F)) := by
            apply eq_neg_of_add_eq_zero_left
            rw [← add_mul, neg_add_cancel, zero_mul]
          rw [hnegcast, hmulneg, sub_neg_eq_add]
        rw [hscalar]
        have hk_eq : k = (k - 1) + 1 := by omega
        have hpc := divisorTransformPosCoeff_succ_succ e m (k - 1)
        rw [show (k - 1) + 1 = k by omega] at hpc
        rw [← hpc]
      · by_cases hkeq : k = m + 1
        · rw [hkeq]
          have hcL : -((m + 1 : ℕ) : ℤ) ≤ 0 ∧
              -((m + 1 : ℕ) : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
          have hc1 : -((m + 1 : ℕ) : ℤ) + 1 ≤ 0 ∧
              -(m : ℤ) ≤ -((m + 1 : ℕ) : ℤ) + 1 := by omega
          have hc2 : ¬ (-((m + 1 : ℕ) : ℤ) ≤ 0 ∧
              -(m : ℤ) ≤ -((m + 1 : ℕ) : ℤ)) := by
            have hm0 : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
            omega
          rw [if_pos hcL, if_pos hc1, if_neg hc2]
          rw [show (-(-((m + 1 : ℕ) : ℤ))).toNat = m + 1 by simp]
          rw [show (-(-((m + 1 : ℕ) : ℤ) + 1)).toNat = m by
            have h1 : -(-((m + 1 : ℕ) : ℤ) + 1) = (m : ℤ) := by push_cast; ring
            rw [h1, Int.toNat_natCast]]
          rw [divisorTransformPosCoeff_self e (m + 1),
            divisorTransformPosCoeff_self e m]
          simp
        · have hkgt : m + 1 < k := by omega
          have hcL : ¬ (-(k : ℤ) ≤ 0 ∧ -((m + 1 : ℕ) : ℤ) ≤ -(k : ℤ)) := by omega
          have hc1 : ¬ (-(k : ℤ) + 1 ≤ 0 ∧ -(m : ℤ) ≤ -(k : ℤ) + 1) := by omega
          have hc2 : ¬ (-(k : ℤ) ≤ 0 ∧ -(m : ℤ) ≤ -(k : ℤ)) := by omega
          rw [if_neg hcL, if_neg hc1, if_neg hc2]
          simp
theorem divisorModePoleTerm_operator (k : ℕ+) :
    divisorModeOperator F (0 : OrdinaryModeRing F) (divisorModePoleTerm F k) =
      (1 : LaurentPolynomial (OrdinaryModeRing F)) +
        divisorModePoleTerm F k *
          AddMonoidAlgebra.single (0 : ℤ)
            (0 - ((k.val : ℕ) : OrdinaryModeRing F) *
              (LaurentPolynomial.T 1 : OrdinaryModeRing F)) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  have h1poly : (1 : LaurentPolynomial (OrdinaryModeRing F)).coeff j =
      if j = 0 then (1 : OrdinaryModeRing F) else 0 := by
    rw [show (1 : LaurentPolynomial (OrdinaryModeRing F)) =
      AddMonoidAlgebra.single (0 : ℤ) (1 : OrdinaryModeRing F) from rfl]
    rw [AddMonoidAlgebra.coeff_single_apply]
    simp [eq_comm]
  have h1ser : (1 : LaurentSeries (OrdinaryModeRing F)).coeff j =
      if j = 0 then (1 : OrdinaryModeRing F) else 0 := by
    rw [show (1 : LaurentSeries (OrdinaryModeRing F)) =
      HahnSeries.single (0 : ℤ) (1 : OrdinaryModeRing F) from
      HahnSeries.single_zero_one.symm]
    rw [HahnSeries.coeff_single]
    simp [eq_comm]
  have hKcoeff : ∀ i : ℤ,
      (divisorTransformPoleNLP (H := OrdinaryCohomologyRing F ℂ) k).coeff i =
        (divisorModePoleTerm F k).coeff i := by
    intro i
    rw [divisorTransformPoleNLP_coeff, divisorModePoleTerm_coeff]
  have hser := congrArg
    (fun x : LaurentSeries (OrdinaryModeRing F) => x.coeff j)
    (divisorTransformPoleNLP_operator (H := OrdinaryCohomologyRing F ℂ)
      (0 : OrdinaryModeRing F) k)
  rw [divisorOperator_coeff, HahnSeries.coeff_add, h1ser,
    HahnSeries.coeff_mul_single_zero, hKcoeff (j + 1), hKcoeff j] at hser
  have hR : ((1 : LaurentPolynomial (OrdinaryModeRing F)) +
      divisorModePoleTerm F k * AddMonoidAlgebra.single (0 : ℤ)
        (0 - ((k.val : ℕ) : OrdinaryModeRing F) *
          (LaurentPolynomial.T 1 : OrdinaryModeRing F))).coeff j =
      (if j = 0 then (1 : OrdinaryModeRing F) else 0) +
        (divisorModePoleTerm F k).coeff j *
          (0 - ((k.val : ℕ) : OrdinaryModeRing F) *
            (LaurentPolynomial.T 1 : OrdinaryModeRing F)) := by
    rw [AddMonoidAlgebra.coeff_add]
    change (1 : LaurentPolynomial (OrdinaryModeRing F)).coeff j +
        (divisorModePoleTerm F k * AddMonoidAlgebra.single (0 : ℤ)
          (0 - ((k.val : ℕ) : OrdinaryModeRing F) *
            (LaurentPolynomial.T 1 : OrdinaryModeRing F))).coeff j = _
    rw [h1poly, AddMonoidAlgebra.coeff_mul_single_zero]
  rw [divisorModeOperator_coeff, hR]
  exact hser
theorem divisorModeSum_polyTerm (e : OrdinaryModeRing F) (m : ℕ) (n : ℤ) :
    divisorModeSum F (divisorModePolyTerm F e m) n =
      divisorModeWeight F n 0 *
        (e + (n : OrdinaryModeRing F) *
          (LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ m := by
  induction m with
  | zero =>
      rw [divisorModePolyTerm_zero]
      change divisorModeSum F (1 : LaurentPolynomial (OrdinaryModeRing F)) n =
        divisorModeWeight F n 0 * 1
      rw [show (1 : LaurentPolynomial (OrdinaryModeRing F)) =
        AddMonoidAlgebra.single (0 : ℤ) (1 : OrdinaryModeRing F) from rfl]
      rw [divisorModeSum_single F 0 1 n]
  | succ m ih =>
      rw [divisorModePolyTerm_succ, divisorModeSum_modeOperator F e
        (divisorModePolyTerm F e m) n, ih]
      rw [← mul_assoc,
        ← divisorModeWeight_comm F n 0
          (e + (n : OrdinaryModeRing F) *
            (LaurentPolynomial.T 1 : OrdinaryModeRing F)),
        mul_assoc, pow_succ']

theorem divisorModeSum_central (f : LaurentPolynomial (OrdinaryModeRing F)) (n : ℤ)
    (hf : ∀ (j : ℤ) (x : OrdinaryModeRing F),
      f.coeff j * x = x * f.coeff j) (x : OrdinaryModeRing F) :
    divisorModeSum F f n * x = x * divisorModeSum F f n := by
  simp only [divisorModeSum, Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  calc (divisorModeWeight F n j * f.coeff j) * x
      = divisorModeWeight F n j * (f.coeff j * x) := by rw [mul_assoc]
    _ = divisorModeWeight F n j * (x * f.coeff j) := by rw [hf j x]
    _ = (divisorModeWeight F n j * x) * f.coeff j := by rw [mul_assoc]
    _ = (x * divisorModeWeight F n j) * f.coeff j := by
        rw [divisorModeWeight_comm F n j x]
    _ = x * (divisorModeWeight F n j * f.coeff j) := by rw [mul_assoc]

theorem divisorModePoleTerm_coeff_central (k : ℕ+) (j : ℤ)
    (x : OrdinaryModeRing F) :
    (divisorModePoleTerm F k).coeff j * x =
      x * (divisorModePoleTerm F k).coeff j := by
  rw [divisorModePoleTerm_coeff]
  by_cases hc : 1 ≤ j ∧ j ≤ (k.val : ℤ)
  · rw [if_pos hc]
    have hz_comm : ∀ y : OrdinaryModeRing F,
        (LaurentPolynomial.T 1 : OrdinaryModeRing F) * y =
          y * (LaurentPolynomial.T 1 : OrdinaryModeRing F) :=
      fun y => (LaurentPolynomial.commute_T 1 y).eq
    have hneg_comm : ∀ y : OrdinaryModeRing F,
        (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) * y =
          y * (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) := by
      intro y
      have hL : (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) * y =
          -((LaurentPolynomial.T 1 : OrdinaryModeRing F) * y) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← add_mul, neg_add_cancel, zero_mul]
      have hR : y * (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) =
          -(y * (LaurentPolynomial.T 1 : OrdinaryModeRing F)) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← mul_add, neg_add_cancel, mul_zero]
      rw [hL, hR, hz_comm y]
    have hpow_comm : ∀ (i : ℕ) (y : OrdinaryModeRing F),
        ((-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ i) * y =
          y * ((-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ i) := by
      intro i y
      induction i with
      | zero => simp
      | succ i ih =>
          calc (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ (i + 1) * y
              = ((-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ i *
                  (-(LaurentPolynomial.T 1 : OrdinaryModeRing F))) * y := by
                    rw [pow_succ]
            _ = (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ i *
                  ((-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) * y) := by
                    rw [mul_assoc]
            _ = (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ i *
                  (y * (-(LaurentPolynomial.T 1 : OrdinaryModeRing F))) := by
                    rw [hneg_comm y]
            _ = ((-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ i * y) *
                  (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) := by
                    rw [← mul_assoc]
            _ = (y * (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ i) *
                  (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) := by rw [ih]
            _ = y * ((-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ i *
                  (-(LaurentPolynomial.T 1 : OrdinaryModeRing F))) := by
                    rw [mul_assoc]
            _ = y * (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ (i + 1) := by
                    rw [pow_succ]
    have hscalar_comm : ∀ (m n : ℕ) (y : OrdinaryModeRing F),
        (((((m : OrdinaryModeRing F) *
            (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ n)) * y) =
          y * (((m : OrdinaryModeRing F) *
            (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ n))) := by
      intro m n y
      calc (((m : OrdinaryModeRing F) *
              (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ n) * y)
          = (m : OrdinaryModeRing F) *
              ((-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ n * y) := by
                rw [mul_assoc]
        _ = (m : OrdinaryModeRing F) *
              (y * (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ n) := by
                rw [hpow_comm n y]
        _ = ((m : OrdinaryModeRing F) * y) *
              (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ n := by
                rw [mul_assoc]
        _ = (y * (m : OrdinaryModeRing F)) *
              (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ n := by
                rw [Nat.cast_comm m y]
        _ = y * ((m : OrdinaryModeRing F) *
              (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ n) := by
                rw [mul_assoc]
    exact hscalar_comm _ _ x
  · rw [if_neg hc]
    simp
theorem laurentCoeff_finset_sum {H : Type*} [Semiring H] {ι : Type}
    (s : Finset ι) (f : ι → LaurentPolynomial H) (i : ℤ) :
    (∑ x ∈ s, f x).coeff i = ∑ x ∈ s, (f x).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add]
      change (f a).coeff i + (∑ x ∈ s, f x).coeff i =
        (f a).coeff i + ∑ x ∈ s, (f x).coeff i
      rw [ih]

theorem divisorModePolyTerm_eq_sum (e : OrdinaryModeRing F) (m : ℕ) :
    divisorModePolyTerm F e m =
      ∑ k ∈ Finset.range (m + 1),
        AddMonoidAlgebra.single (-(k : ℤ)) (divisorTransformPosCoeff e m k) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [divisorModePolyTerm_coeff, laurentCoeff_finset_sum]
  by_cases hcond : i ≤ 0 ∧ -(m : ℤ) ≤ i
  · rw [if_pos hcond]
    let k : ℕ := (-i).toNat
    have hk : (k : ℤ) = -i := Int.toNat_of_nonneg (by omega)
    have hkm : k ≤ m := by omega
    have hmem : k ∈ Finset.range (m + 1) := by
      rw [Finset.mem_range]
      omega
    have hjeq : i = -(k : ℤ) := by omega
    rw [Finset.sum_eq_single k]
    · rw [AddMonoidAlgebra.coeff_single_apply, if_pos hjeq.symm]
    · intro k' hk' hne
      rw [AddMonoidAlgebra.coeff_single_apply]
      have hne' : -(k' : ℤ) ≠ i := by
        intro heq
        apply hne
        have h1 : (k' : ℤ) = (k : ℤ) := by omega
        exact_mod_cast h1
      rw [if_neg hne']
    · intro hnot
      exact absurd hmem hnot
  · rw [if_neg hcond]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    rw [AddMonoidAlgebra.coeff_single_apply]
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : -(k : ℤ) ≠ i := by
      intro heq
      apply hcond
      constructor <;> omega
    rw [if_neg hne]

theorem divisorModePoleTerm_eq_sum (k : ℕ+) :
    divisorModePoleTerm F k =
      ∑ i ∈ Finset.range k.val,
        AddMonoidAlgebra.single ((i + 1 : ℕ) : ℤ)
          (((((k.val - 1).descFactorial i : ℕ) : OrdinaryModeRing F) *
            (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ i)) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [divisorModePoleTerm_coeff, laurentCoeff_finset_sum]
  by_cases hcond : 1 ≤ j ∧ j ≤ (k.val : ℤ)
  · rw [if_pos hcond]
    let i : ℕ := (j - 1).toNat
    have hto : (i : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
    have hi : i ∈ Finset.range k.val := by
      rw [Finset.mem_range]
      omega
    have hjeq : ((i + 1 : ℕ) : ℤ) = j := by
      push_cast
      omega
    rw [Finset.sum_eq_single i]
    · rw [AddMonoidAlgebra.coeff_single_apply, if_pos hjeq]
    · intro i' hi' hne
      rw [AddMonoidAlgebra.coeff_single_apply]
      have hne' : ((i' + 1 : ℕ) : ℤ) ≠ j := by
        intro heq
        apply hne
        have h1 : ((i' + 1 : ℕ) : ℤ) = ((i + 1 : ℕ) : ℤ) := by
          rw [heq, hjeq]
        have h2 : i' + 1 = i + 1 := by exact_mod_cast h1
        omega
      rw [if_neg hne']
    · intro hnot
      exact absurd hi hnot
  · rw [if_neg hcond]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [AddMonoidAlgebra.coeff_single_apply]
    have hi_lt : i < k.val := Finset.mem_range.mp hi
    have hne : ((i + 1 : ℕ) : ℤ) ≠ j := by
      intro heq
      apply hcond
      constructor <;> omega
    rw [if_neg hne]
theorem divisorModeSum_poleTerm_nonneg (k : ℕ+) (n : ℤ) (hn : 0 ≤ n) :
    divisorModeSum F (divisorModePoleTerm F k) n =
      divisorModeWeight F n 0 *
        ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
          algebraMap ℂ (OrdinaryModeRing F)
            (((n : ℂ) + ((k.val : ℕ) : ℂ))⁻¹)) := by
  let z : OrdinaryModeRing F := LaurentPolynomial.T 1
  let P := divisorModePoleTerm F k
  let M := divisorModeSum F P n
  have hMcentral : ∀ x : OrdinaryModeRing F, M * x = x * M := by
    intro x
    exact divisorModeSum_central F P n (divisorModePoleTerm_coeff_central F k) x
  have hEq : (0 + (n : OrdinaryModeRing F) * z) * M =
      divisorModeWeight F n 0 * (1 : OrdinaryModeRing F) +
        M * (0 - ((k.val : ℕ) : OrdinaryModeRing F) * z) := by
    have h := congrArg (fun f => divisorModeSum F f n)
      (divisorModePoleTerm_operator (F := F) k)
    rw [divisorModeSum_modeOperator F 0 P n] at h
    rw [divisorModeSum_add, divisorModeSum_mul_single] at h
    rw [show (1 : LaurentPolynomial (OrdinaryModeRing F)) =
      AddMonoidAlgebra.single (0 : ℤ) (1 : OrdinaryModeRing F) from rfl,
      divisorModeSum_single] at h
    simpa [M, P, z] using h
  have hmulc : M * (0 - ((k.val : ℕ) : OrdinaryModeRing F) * z) =
      -((((k.val : ℕ) : OrdinaryModeRing F) * z) * M) := by
    have hMneg : M * (0 - ((k.val : ℕ) : OrdinaryModeRing F) * z) =
        -(M * (((k.val : ℕ) : OrdinaryModeRing F) * z)) := by
      rw [zero_sub]
      apply eq_neg_of_add_eq_zero_left
      rw [← mul_add, neg_add_cancel, mul_zero]
    rw [hMneg]
    congr 1
    exact hMcentral (((k.val : ℕ) : OrdinaryModeRing F) * z)
  rw [hmulc, zero_add, mul_one] at hEq
  have hEq2 : (((n : OrdinaryModeRing F) * z) * M) +
      ((((k.val : ℕ) : OrdinaryModeRing F) * z) * M) =
      divisorModeWeight F n 0 := by
    calc (((n : OrdinaryModeRing F) * z) * M) +
          ((((k.val : ℕ) : OrdinaryModeRing F) * z) * M)
        = (divisorModeWeight F n 0 +
            -((((k.val : ℕ) : OrdinaryModeRing F) * z) * M)) +
            ((((k.val : ℕ) : OrdinaryModeRing F) * z) * M) := by rw [hEq]
      _ = divisorModeWeight F n 0 := by abel
  have hassoc : (((n : OrdinaryModeRing F) * z) * M) +
      ((((k.val : ℕ) : OrdinaryModeRing F) * z) * M) =
      ((((n + (k.val : ℤ) : ℤ)) : OrdinaryModeRing F) * z) * M := by
    rw [← add_mul, ← add_mul]
    rw [← Int.cast_natCast (R := OrdinaryModeRing F) k.val, ← Int.cast_add]
  have hmain : ((((n + (k.val : ℤ) : ℤ)) : OrdinaryModeRing F) * z) * M =
      divisorModeWeight F n 0 := by
    calc ((((n + (k.val : ℤ) : ℤ)) : OrdinaryModeRing F) * z) * M
        = (((n : OrdinaryModeRing F) * z) * M) +
            ((((k.val : ℕ) : OrdinaryModeRing F) * z) * M) := hassoc.symm
      _ = divisorModeWeight F n 0 := hEq2
  let d : ℂ := (n : ℂ) + ((k.val : ℕ) : ℂ)
  have hcast : (((n + (k.val : ℤ) : ℤ)) : OrdinaryModeRing F) =
      algebraMap ℂ (OrdinaryModeRing F) d := by
    dsimp only [d]
    rw [Int.cast_add, Int.cast_natCast, map_add]
    congr 1
    · exact (map_intCast (algebraMap ℂ (OrdinaryModeRing F)) n).symm
    · exact (map_natCast (algebraMap ℂ (OrdinaryModeRing F)) k.val).symm
  have hdne : d ≠ 0 := by
    dsimp only [d]
    have hne_int : n + (k.val : ℤ) ≠ 0 := by
      have hkpos : (1 : ℤ) ≤ (k.val : ℤ) := by exact_mod_cast k.property
      omega
    have hcastd : (n : ℂ) + ((k.val : ℕ) : ℂ) =
        ((n + (k.val : ℤ) : ℤ) : ℂ) := by
      push_cast
      ring
    rw [hcastd]
    exact_mod_cast hne_int
  have hTinv : (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) * z = 1 := by
    dsimp only [z]
    rw [← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 by norm_num,
      LaurentPolynomial.T_zero]
  have hinv : ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
        algebraMap ℂ (OrdinaryModeRing F) d⁻¹) *
        (algebraMap ℂ (OrdinaryModeRing F) d * z) = 1 := by
    calc ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
          algebraMap ℂ (OrdinaryModeRing F) d⁻¹) *
          (algebraMap ℂ (OrdinaryModeRing F) d * z)
        = (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            (algebraMap ℂ (OrdinaryModeRing F) d⁻¹ *
              (algebraMap ℂ (OrdinaryModeRing F) d * z)) := by
              rw [mul_assoc (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F)
                (algebraMap ℂ (OrdinaryModeRing F) d⁻¹)
                (algebraMap ℂ (OrdinaryModeRing F) d * z)]
      _ = (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            ((algebraMap ℂ (OrdinaryModeRing F) d⁻¹ *
              algebraMap ℂ (OrdinaryModeRing F) d) * z) := by
              rw [← mul_assoc (algebraMap ℂ (OrdinaryModeRing F) d⁻¹)
                (algebraMap ℂ (OrdinaryModeRing F) d) z]
      _ = (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            ((algebraMap ℂ (OrdinaryModeRing F) (d⁻¹ * d)) * z) := by
              rw [← map_mul]
      _ = (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            ((algebraMap ℂ (OrdinaryModeRing F) 1) * z) := by
              rw [inv_mul_cancel₀ hdne]
      _ = (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) * z := by
              rw [map_one, one_mul]
      _ = 1 := hTinv
  have hM_eq : M = ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
        algebraMap ℂ (OrdinaryModeRing F) d⁻¹) * divisorModeWeight F n 0 := by
    calc M = 1 * M := (one_mul M).symm
      _ = (((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            algebraMap ℂ (OrdinaryModeRing F) d⁻¹) *
            (algebraMap ℂ (OrdinaryModeRing F) d * z)) * M := by rw [hinv]
      _ = ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            algebraMap ℂ (OrdinaryModeRing F) d⁻¹) *
            ((algebraMap ℂ (OrdinaryModeRing F) d * z) * M) := by
              rw [mul_assoc]
      _ = ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            algebraMap ℂ (OrdinaryModeRing F) d⁻¹) * divisorModeWeight F n 0 := by
              rw [← hcast]
              exact congrArg _ hmain
  calc M = ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
        algebraMap ℂ (OrdinaryModeRing F) d⁻¹) * divisorModeWeight F n 0 := hM_eq
    _ = divisorModeWeight F n 0 *
          ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            algebraMap ℂ (OrdinaryModeRing F) d⁻¹) :=
        (divisorModeWeight_comm F n 0
          ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            algebraMap ℂ (OrdinaryModeRing F) d⁻¹)).symm
theorem divisorModeSum_poleTerm_neg (k : ℕ+) (l : ℕ+) :
    divisorModeSum F (divisorModePoleTerm F k) (-(l.val : ℤ)) =
      if k = l then
        ((((l.val - 1).factorial : ℕ)) : OrdinaryModeRing F) *
          (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ (l.val - 1)
      else 0 := by
  let z : OrdinaryModeRing F := LaurentPolynomial.T 1
  let P := divisorModePoleTerm F k
  let n : ℤ := -(l.val : ℤ)
  let M := divisorModeSum F P n
  have hlv : 1 ≤ l.val := l.property
  have hMcentral : ∀ x : OrdinaryModeRing F, M * x = x * M := by
    intro x
    exact divisorModeSum_central F P n (divisorModePoleTerm_coeff_central F k) x
  have hw0 : divisorModeWeight F n 0 = 0 := by
    rw [divisorModeWeight]
    have hnot : ¬ (0 : ℤ) ≤ n + 0 := by dsimp only [n]; omega
    rw [if_neg hnot]
  have hEq : (0 + (n : OrdinaryModeRing F) * z) * M =
      divisorModeWeight F n 0 * (1 : OrdinaryModeRing F) +
        M * (0 - ((k.val : ℕ) : OrdinaryModeRing F) * z) := by
    have h := congrArg (fun f => divisorModeSum F f n)
      (divisorModePoleTerm_operator (F := F) k)
    rw [divisorModeSum_modeOperator F 0 P n] at h
    rw [divisorModeSum_add, divisorModeSum_mul_single] at h
    rw [show (1 : LaurentPolynomial (OrdinaryModeRing F)) =
      AddMonoidAlgebra.single (0 : ℤ) (1 : OrdinaryModeRing F) from rfl,
      divisorModeSum_single] at h
    simpa [M, P, z] using h
  have hmulc : M * (0 - ((k.val : ℕ) : OrdinaryModeRing F) * z) =
      -((((k.val : ℕ) : OrdinaryModeRing F) * z) * M) := by
    have hMneg : M * (0 - ((k.val : ℕ) : OrdinaryModeRing F) * z) =
        -(M * (((k.val : ℕ) : OrdinaryModeRing F) * z)) := by
      rw [zero_sub]
      apply eq_neg_of_add_eq_zero_left
      rw [← mul_add, neg_add_cancel, mul_zero]
    rw [hMneg]
    congr 1
    exact hMcentral (((k.val : ℕ) : OrdinaryModeRing F) * z)
  rw [hmulc, zero_add, mul_one, hw0] at hEq
  have hEq2 : (((n : OrdinaryModeRing F) * z) * M) +
      ((((k.val : ℕ) : OrdinaryModeRing F) * z) * M) = 0 := by
    calc (((n : OrdinaryModeRing F) * z) * M) +
          ((((k.val : ℕ) : OrdinaryModeRing F) * z) * M)
        = (0 + -((((k.val : ℕ) : OrdinaryModeRing F) * z) * M)) +
            ((((k.val : ℕ) : OrdinaryModeRing F) * z) * M) := by rw [hEq]
      _ = 0 := by abel
  have hassoc : (((n : OrdinaryModeRing F) * z) * M) +
      ((((k.val : ℕ) : OrdinaryModeRing F) * z) * M) =
      ((((n + (k.val : ℤ) : ℤ)) : OrdinaryModeRing F) * z) * M := by
    rw [← add_mul, ← add_mul]
    rw [← Int.cast_natCast (R := OrdinaryModeRing F) k.val, ← Int.cast_add]
  have hmain0 : ((((n + (k.val : ℤ) : ℤ)) : OrdinaryModeRing F) * z) * M = 0 := by
    calc ((((n + (k.val : ℤ) : ℤ)) : OrdinaryModeRing F) * z) * M
        = (((n : OrdinaryModeRing F) * z) * M) +
            ((((k.val : ℕ) : OrdinaryModeRing F) * z) * M) := hassoc.symm
      _ = 0 := hEq2
  by_cases hkl : k = l
  · rw [if_pos hkl]
    subst l
    have hkpos : 1 ≤ k.val := k.property
    have hMsum : M = ∑ j ∈ Finset.Icc 1 (k.val : ℤ),
        divisorModeWeight F n j * (divisorModePoleTerm F k).coeff j := by
      dsimp only [M]
      rw [divisorModeSum, Finsupp.sum]
      have hsub : (divisorModePoleTerm F k).coeff.support ⊆
          Finset.Icc 1 (k.val : ℤ) := by
        intro j hj
        have hne : (divisorModePoleTerm F k).coeff j ≠ 0 :=
          Finsupp.mem_support_iff.mp hj
        rw [divisorModePoleTerm_coeff] at hne
        by_contra hnot
        have hc : ¬ (1 ≤ j ∧ j ≤ (k.val : ℤ)) := by
          intro hc
          exact hnot (Finset.mem_Icc.mpr hc)
        rw [if_neg hc] at hne
        exact hne rfl
      have hzero : ∀ j ∈ Finset.Icc 1 (k.val : ℤ),
          j ∉ (divisorModePoleTerm F k).coeff.support →
            divisorModeWeight F n j * (divisorModePoleTerm F k).coeff j = 0 := by
        intro j hj hnot
        have h0 : (divisorModePoleTerm F k).coeff j = 0 := by
          by_contra hc
          exact hnot (Finsupp.mem_support_iff.mpr hc)
        rw [h0, mul_zero]
      exact Finset.sum_subset hsub hzero
    have hsum_eq : (∑ j ∈ Finset.Icc 1 (k.val : ℤ),
        divisorModeWeight F n j * (divisorModePoleTerm F k).coeff j) =
        ((((k.val - 1).factorial : ℕ)) : OrdinaryModeRing F) *
          (-z) ^ (k.val - 1) := by
      rw [Finset.sum_eq_single (k.val : ℤ)]
      · have hjcond : 1 ≤ (k.val : ℤ) ∧
            (k.val : ℤ) ≤ (k.val : ℤ) := by
          constructor <;> omega
        rw [divisorModePoleTerm_coeff, if_pos hjcond]
        have hweight : divisorModeWeight F n (k.val : ℤ) = 1 := by
          rw [divisorModeWeight]
          have hcond : (0 : ℤ) ≤ n + (k.val : ℤ) := by dsimp only [n]; omega
          rw [if_pos hcond]
          have hzero : n + (k.val : ℤ) = 0 := by dsimp only [n]; omega
          rw [hzero]
          simp
        rw [hweight, one_mul]
        have hj1 : ((k.val : ℤ) - 1).toNat = k.val - 1 := by
          have h1 : (k.val : ℤ) - 1 = ((k.val - 1 : ℕ) : ℤ) := by omega
          rw [h1, Int.toNat_natCast]
        rw [hj1, Nat.descFactorial_self]
      · intro j hj hne
        have hj_le : j ≤ (k.val : ℤ) := (Finset.mem_Icc.mp hj).2
        have hjlt : j < (k.val : ℤ) := by omega
        have hw : divisorModeWeight F n j = 0 := by
          rw [divisorModeWeight]
          have hnot : ¬ (0 : ℤ) ≤ n + j := by dsimp only [n]; omega
          rw [if_neg hnot]
        rw [hw, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩) hnot
    calc M = ∑ j ∈ Finset.Icc 1 (k.val : ℤ),
        divisorModeWeight F n j * (divisorModePoleTerm F k).coeff j := hMsum
      _ = ((((k.val - 1).factorial : ℕ)) : OrdinaryModeRing F) *
          (-z) ^ (k.val - 1) := hsum_eq
      _ = ((((k.val - 1).factorial : ℕ)) : OrdinaryModeRing F) *
          (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ (k.val - 1) := by
            dsimp only [z]
  · rw [if_neg hkl]
    let d : ℂ := (n : ℂ) + ((k.val : ℕ) : ℂ)
    have hcast : (((n + (k.val : ℤ) : ℤ)) : OrdinaryModeRing F) =
        algebraMap ℂ (OrdinaryModeRing F) d := by
      dsimp only [d]
      rw [Int.cast_add, Int.cast_natCast, map_add]
      congr 1
      · exact (map_intCast (algebraMap ℂ (OrdinaryModeRing F)) n).symm
      · exact (map_natCast (algebraMap ℂ (OrdinaryModeRing F)) k.val).symm
    have hdne : d ≠ 0 := by
      dsimp only [d]
      have h1 : ((n : ℂ) + ((k.val : ℕ) : ℂ)) =
          ((k.val : ℂ) - (l.val : ℂ)) := by
        dsimp only [n]
        push_cast
        ring
      rw [h1]
      have hne_val : k.val ≠ l.val := fun hv => hkl (Subtype.ext hv)
      exact sub_ne_zero.mpr (by exact_mod_cast hne_val)
    have hTinv : (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) * z = 1 := by
      dsimp only [z]
      rw [← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 by norm_num,
        LaurentPolynomial.T_zero]
    have hinv : ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
          algebraMap ℂ (OrdinaryModeRing F) d⁻¹) *
          (algebraMap ℂ (OrdinaryModeRing F) d * z) = 1 := by
      calc ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            algebraMap ℂ (OrdinaryModeRing F) d⁻¹) *
            (algebraMap ℂ (OrdinaryModeRing F) d * z)
          = (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
              (algebraMap ℂ (OrdinaryModeRing F) d⁻¹ *
                (algebraMap ℂ (OrdinaryModeRing F) d * z)) := by
              rw [mul_assoc (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F)
                (algebraMap ℂ (OrdinaryModeRing F) d⁻¹)
                (algebraMap ℂ (OrdinaryModeRing F) d * z)]
        _ = (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
              ((algebraMap ℂ (OrdinaryModeRing F) d⁻¹ *
                algebraMap ℂ (OrdinaryModeRing F) d) * z) := by
              rw [← mul_assoc (algebraMap ℂ (OrdinaryModeRing F) d⁻¹)
                (algebraMap ℂ (OrdinaryModeRing F) d) z]
        _ = (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
              ((algebraMap ℂ (OrdinaryModeRing F) (d⁻¹ * d)) * z) := by
                rw [← map_mul]
        _ = (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
              ((algebraMap ℂ (OrdinaryModeRing F) 1) * z) := by
                rw [inv_mul_cancel₀ hdne]
        _ = (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) * z := by
                rw [map_one, one_mul]
        _ = 1 := hTinv
    have hMzero : M = 0 := by
      calc M = 1 * M := (one_mul M).symm
        _ = (((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
              algebraMap ℂ (OrdinaryModeRing F) d⁻¹) *
              (algebraMap ℂ (OrdinaryModeRing F) d * z)) * M := by rw [hinv]
        _ = ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
              algebraMap ℂ (OrdinaryModeRing F) d⁻¹) *
              ((algebraMap ℂ (OrdinaryModeRing F) d * z) * M) := by
                rw [mul_assoc]
        _ = ((LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
              algebraMap ℂ (OrdinaryModeRing F) d⁻¹) * 0 := by
                rw [← hcast]
                exact congrArg _ hmain0
        _ = 0 := mul_zero _
    exact hMzero
theorem divisorModeSum_NLP (e : OrdinaryModeRing F)
    (p : Polynomial (OrdinaryModeRing F))
    (a : ℕ+ →₀ OrdinaryModeRing F) (n : ℤ) :
    divisorModeSum F (divisorTransformNLP e p a) n =
      (∑ m ∈ p.support,
          (divisorModeSum F (divisorModePolyTerm F e m) n) * p.coeff m) +
        ∑ k ∈ a.support,
          (divisorModeSum F (divisorModePoleTerm F k) n) * a k := by
  rw [divisorTransformNLP, divisorModeSum_add, divisorModeSum_finset_sum,
    divisorModeSum_finset_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    have hpoly :
        (∑ k ∈ Finset.range (m + 1),
          AddMonoidAlgebra.single (-(k : ℤ))
            (divisorTransformPosCoeff e m k * p.coeff m)) =
          divisorModePolyTerm F e m *
            AddMonoidAlgebra.single (0 : ℤ) (p.coeff m) := by
      rw [divisorModePolyTerm_eq_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [AddMonoidAlgebra.single_mul_single]
      simp
    rw [hpoly, divisorModeSum_mul_single]
  · apply Finset.sum_congr rfl
    intro k hk
    have hpole :
        (∑ i ∈ Finset.range k.val,
          AddMonoidAlgebra.single ((i + 1 : ℕ) : ℤ)
            (((((k.val - 1).descFactorial i : ℕ) : OrdinaryModeRing F) *
              (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ i) * a k)) =
          divisorModePoleTerm F k *
            AddMonoidAlgebra.single (0 : ℤ) (a k) := by
      rw [divisorModePoleTerm_eq_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [AddMonoidAlgebra.single_mul_single]
      simp
    rw [hpole, divisorModeSum_mul_single]
theorem divisorModeSum_NLP_poly (e : OrdinaryModeRing F)
    (p : Polynomial (OrdinaryModeRing F)) (n : ℤ)
    (he : ∀ x : OrdinaryModeRing F, e * x = x * e) :
    (∑ m ∈ p.support,
        (divisorModeSum F (divisorModePolyTerm F e m) n) * p.coeff m)
      = divisorModeWeight F n 0 *
        p.eval (e + (n : OrdinaryModeRing F) *
          (LaurentPolynomial.T 1 : OrdinaryModeRing F)) := by
  let A := OrdinaryModeRing F
  let w : A := e + (n : A) * (LaurentPolynomial.T 1 : A)
  have hz_comm : ∀ x : A,
      (LaurentPolynomial.T 1 : A) * x = x * (LaurentPolynomial.T 1 : A) :=
    fun x => (LaurentPolynomial.commute_T 1 x).eq
  have hw_comm : ∀ x : A, w * x = x * w := by
    intro x
    dsimp only [w]
    calc (e + (n : A) * (LaurentPolynomial.T 1 : A)) * x
        = e * x + ((n : A) * (LaurentPolynomial.T 1 : A)) * x := by rw [add_mul]
      _ = x * e + ((n : A) * (LaurentPolynomial.T 1 : A)) * x := by rw [he x]
      _ = x * e + (n : A) * ((LaurentPolynomial.T 1 : A) * x) := by rw [mul_assoc]
      _ = x * e + (n : A) * (x * (LaurentPolynomial.T 1 : A)) := by rw [hz_comm x]
      _ = x * e + ((n : A) * x) * (LaurentPolynomial.T 1 : A) := by rw [← mul_assoc]
      _ = x * e + (x * (n : A)) * (LaurentPolynomial.T 1 : A) := by
            rw [Int.cast_comm n x]
      _ = x * e + x * ((n : A) * (LaurentPolynomial.T 1 : A)) := by rw [mul_assoc]
      _ = x * (e + (n : A) * (LaurentPolynomial.T 1 : A)) := by rw [mul_add]
  have hwpow_comm : ∀ (m : ℕ) (x : A), w ^ m * x = x * w ^ m := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
        calc w ^ (m + 1) * x = (w ^ m * w) * x := by rw [pow_succ]
          _ = w ^ m * (w * x) := by rw [mul_assoc]
          _ = w ^ m * (x * w) := by rw [hw_comm x]
          _ = (w ^ m * x) * w := by rw [← mul_assoc]
          _ = (x * w ^ m) * w := by rw [ih]
          _ = x * (w ^ m * w) := by rw [mul_assoc]
          _ = x * w ^ (m + 1) := by rw [pow_succ]
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [divisorModeSum_polyTerm F e m n]
  change (divisorModeWeight F n 0 * w ^ m) * p.coeff m =
    divisorModeWeight F n 0 * (p.coeff m * w ^ m)
  calc (divisorModeWeight F n 0 * w ^ m) * p.coeff m
      = divisorModeWeight F n 0 * (w ^ m * p.coeff m) := by rw [mul_assoc]
    _ = divisorModeWeight F n 0 * (p.coeff m * w ^ m) := by
        rw [hwpow_comm m (p.coeff m)]

theorem divisorModeSum_NLP_pole_nonneg
    (a : ℕ+ →₀ OrdinaryModeRing F) (n : ℤ) (hn : 0 ≤ n) :
    (∑ k ∈ a.support,
        (divisorModeSum F (divisorModePoleTerm F k) n) * a k)
      = divisorModeWeight F n 0 *
        a.sum (fun k m =>
          (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            algebraMap ℂ (OrdinaryModeRing F)
              (((n : ℂ) + ((k.val : ℕ) : ℂ))⁻¹) * m) := by
  rw [Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [divisorModeSum_poleTerm_nonneg F k n hn, mul_assoc]

theorem divisorModeSum_NLP_pole_neg
    (a : ℕ+ →₀ OrdinaryModeRing F) (l : ℕ+) :
    (∑ k ∈ a.support,
        (divisorModeSum F (divisorModePoleTerm F k) (-(l.val : ℤ))) * a k)
      = (((((l.val - 1).factorial : ℕ) : OrdinaryModeRing F) *
          (-(LaurentPolynomial.T 1 : OrdinaryModeRing F)) ^ (l.val - 1)) * a l) := by
  by_cases hl : l ∈ a.support
  · rw [Finset.sum_eq_single l]
    · rw [divisorModeSum_poleTerm_neg F l l, if_pos rfl]
    · intro k hk hne
      rw [divisorModeSum_poleTerm_neg F k l, if_neg hne]
      simp
    · intro hnot
      exact absurd hl hnot
  · have hzero : a l = 0 := by
      by_contra h
      exact hl (Finsupp.mem_support_iff.mpr h)
    rw [hzero, mul_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hkl : ¬ k = l := by
      intro h
      exact hl (h ▸ hk)
    rw [divisorModeSum_poleTerm_neg F k l, if_neg hkl]
    simp

theorem divisorModeSum_eq_coeff_sum
    (f : LaurentPolynomial (OrdinaryModeRing F)) (n : ℤ) :
    divisorModeSum F f n =
      ∑ i ∈ (f.coeff.support.image (fun j : ℤ => n + j)).filter
          (fun i : ℤ => 0 ≤ i),
        algebraMap ℂ (OrdinaryModeRing F)
            ((((i.toNat.factorial : ℕ) : ℂ))⁻¹) *
          (LaurentPolynomial.T (-i) : OrdinaryModeRing F) * f.coeff (i - n) := by
  rw [divisorModeSum, Finsupp.sum, Finset.sum_filter, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [add_sub_cancel_left]
    rw [divisorModeWeight]
    by_cases hcond : 0 ≤ n + j
    · rw [if_pos hcond, if_pos hcond]
    · rw [if_neg hcond, if_neg hcond, zero_mul]
  · intro j1 hj1 j2 hj2 heq
    exact add_left_cancel heq

theorem divisorModeWeight_zero_nat (N : ℕ) :
    divisorModeWeight F (N : ℤ) 0 =
      (LaurentPolynomial.T (-(N : ℤ)) : OrdinaryModeRing F) *
        algebraMap ℂ (OrdinaryModeRing F) (((N.factorial : ℕ) : ℂ))⁻¹ := by
  rw [divisorModeWeight]
  have hcond : (0 : ℤ) ≤ (N : ℤ) + 0 := by omega
  rw [if_pos hcond]
  have hto : ((N : ℤ) + 0).toNat = N := by simp
  have hneg : -((N : ℤ) + 0) = -(N : ℤ) := by ring
  rw [hto, hneg]
  exact Algebra.commutes (((N.factorial : ℕ) : ℂ))⁻¹
    (LaurentPolynomial.T (-(N : ℤ)) : OrdinaryModeRing F)

theorem neg_one_mul_mode (x : OrdinaryModeRing F) :
    (-1 : OrdinaryModeRing F) * x = -x := by
  apply eq_neg_of_add_eq_zero_left
  calc (-1 : OrdinaryModeRing F) * x + x
      = (-1 : OrdinaryModeRing F) * x + (1 : OrdinaryModeRing F) * x := by
        rw [one_mul]
    _ = ((-1 : OrdinaryModeRing F) + 1) * x := by rw [← add_mul]
    _ = (0 : OrdinaryModeRing F) * x := by rw [neg_add_cancel]
    _ = 0 := zero_mul _

theorem divisorModeWeight_neg_zero (k : ℕ+) :
    divisorModeWeight F (-(k.val : ℤ)) 0 = 0 := by
  rw [divisorModeWeight]
  have hnot : ¬ (0 : ℤ) ≤ -(k.val : ℤ) + 0 := by
    have hkpos : (0 : ℤ) < (k.val : ℤ) := by exact_mod_cast k.property
    omega
  rw [if_neg hnot]

theorem eval_comp_neg_X {A : Type*} [Ring A] (p : Polynomial A) (x : A) :
    (p.comp (-Polynomial.X)).eval x = p.eval (-x) := by
  have hcomp : (-Polynomial.X : Polynomial A) = Polynomial.C (-1) * Polynomial.X := by
    rw [Polynomial.C_neg, Polynomial.C_1, neg_mul, one_mul]
  rw [hcomp, ← Polynomial.eval₂_id]
  rw [Polynomial.eval₂_comp_C_mul_X (f := RingHom.id A) (β := x) (c := -1)]
  · rw [Polynomial.eval₂_id]
    simp
  · exact Commute.neg_left (Commute.one_left x)

theorem divisorMode_some_nonneg
    (d : Subalgebra.center ℂ (OrdinaryModeRing F))
    (p : Polynomial (OrdinaryModeRing F))
    (a : ℕ+ →₀ OrdinaryModeRing F) (N : ℕ) :
    fixedDivisorOrdinaryDiscreteMode F (some d) p a (N : ℤ) =
      divisorModeSum F (divisorTransformNLP d.val p a) (N : ℤ) := by
  have hcoeff := (fixedDivisorOrdinaryDiscreteMode_coefficients F (some d) p a).1 N
  rw [hcoeff]
  rw [divisorModeSum_NLP F d.val p a (N : ℤ),
    divisorModeSum_NLP_poly F d.val p (N : ℤ)
      (fun x => (Subalgebra.mem_center_iff.mp d.property x).symm),
    divisorModeSum_NLP_pole_nonneg F a (N : ℤ) (by omega),
    divisorModeWeight_zero_nat F N]
  rw [mul_add]
  dsimp only [Option.elim]
  simp only [one_mul, Int.cast_natCast]
  rw [add_comm ((N : OrdinaryModeRing F) *
    (LaurentPolynomial.T 1 : OrdinaryModeRing F)) d.val]

theorem divisorMode_some_neg
    (d : Subalgebra.center ℂ (OrdinaryModeRing F))
    (p : Polynomial (OrdinaryModeRing F))
    (a : ℕ+ →₀ OrdinaryModeRing F) (k : ℕ+) :
    fixedDivisorOrdinaryDiscreteMode F (some d) p a (-(k.val : ℤ)) =
      divisorModeSum F (divisorTransformNLP d.val p a) (-(k.val : ℤ)) := by
  have hcoeff := (fixedDivisorOrdinaryDiscreteMode_coefficients F (some d) p a).2 k
  rw [hcoeff]
  rw [divisorModeSum_NLP F d.val p a (-(k.val : ℤ)),
    divisorModeSum_NLP_poly F d.val p (-(k.val : ℤ))
      (fun x => (Subalgebra.mem_center_iff.mp d.property x).symm),
    divisorModeSum_NLP_pole_neg F a k,
    divisorModeWeight_neg_zero F k, zero_mul, zero_add]
  simp

theorem divisorMode_none_nonneg
    (p : Polynomial (OrdinaryModeRing F))
    (a : ℕ+ →₀ OrdinaryModeRing F) (N : ℕ) :
    fixedDivisorOrdinaryDiscreteMode F none p a (N : ℤ) =
      divisorModeSum F (divisorTransformNLP 0 (p.comp (-Polynomial.X)) (-a)) (N : ℤ) := by
  have hcoeff := (fixedDivisorOrdinaryDiscreteMode_coefficients F none p a).1 N
  rw [hcoeff]
  rw [divisorModeSum_NLP F 0 (p.comp (-Polynomial.X)) (-a) (N : ℤ),
    divisorModeSum_NLP_poly F 0 (p.comp (-Polynomial.X)) (N : ℤ)
      (by intro x; rw [zero_mul, mul_zero]),
    divisorModeSum_NLP_pole_nonneg F (-a) (N : ℤ) (by omega),
    divisorModeWeight_zero_nat F N]
  rw [mul_add]
  refine congrArg₂ (fun x y : OrdinaryModeRing F => x + y) ?_ ?_
  · congr 1
    dsimp only [Option.elim]
    rw [show (0 : OrdinaryModeRing F) +
          ((N : ℤ) : OrdinaryModeRing F) *
            (LaurentPolynomial.T 1 : OrdinaryModeRing F) =
          ((N : OrdinaryModeRing F) *
            (LaurentPolynomial.T 1 : OrdinaryModeRing F)) by
        rw [Int.cast_natCast, zero_add]]
    rw [eval_comp_neg_X]
  · congr 1
    have hsumneg :
        (-a).sum (fun k m =>
          (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            algebraMap ℂ (OrdinaryModeRing F)
              ((((N : ℤ) : ℂ) + ((k.val : ℕ) : ℂ))⁻¹) * m) =
        a.sum (fun k m =>
          (LaurentPolynomial.T (-1 : ℤ) : OrdinaryModeRing F) *
            algebraMap ℂ (OrdinaryModeRing F)
              (((N : ℂ) + ((k.val : ℕ) : ℂ))⁻¹) * ((-1) * m)) := by
      rw [Finsupp.sum, Finsupp.sum]
      have hsupp : (-a).support = a.support := by ext k; simp
      rw [hsupp]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finsupp.neg_apply, neg_one_mul_mode]
      simp only [Int.cast_natCast]
    rw [hsumneg]
    dsimp only [Option.elim]

theorem divisorMode_none_neg
    (p : Polynomial (OrdinaryModeRing F))
    (a : ℕ+ →₀ OrdinaryModeRing F) (k : ℕ+) :
    fixedDivisorOrdinaryDiscreteMode F none p a (-(k.val : ℤ)) =
      divisorModeSum F (divisorTransformNLP 0 (p.comp (-Polynomial.X)) (-a))
        (-(k.val : ℤ)) := by
  have hcoeff := (fixedDivisorOrdinaryDiscreteMode_coefficients F none p a).2 k
  rw [hcoeff]
  rw [divisorModeSum_NLP F 0 (p.comp (-Polynomial.X)) (-a) (-(k.val : ℤ)),
    divisorModeSum_NLP_poly F 0 (p.comp (-Polynomial.X)) (-(k.val : ℤ))
      (by intro x; rw [zero_mul, mul_zero]),
    divisorModeSum_NLP_pole_neg F (-a) k,
    divisorModeWeight_neg_zero F k, zero_mul, zero_add]
  dsimp only [Option.elim]
  rw [Finsupp.neg_apply, neg_one_mul_mode]

theorem discreteMode_eq_nlp (exc : Option (Subalgebra.center ℂ (OrdinaryModeRing F)))
    (p : Polynomial (OrdinaryModeRing F))
    (a : ℕ+ →₀ OrdinaryModeRing F) (n : ℤ) :
    fixedDivisorOrdinaryDiscreteMode F exc p a n =
      divisorModeSum F
        (divisorTransformNLP (exc.elim 0 (fun d => d.val))
          (match exc with | none => p.comp (-Polynomial.X) | some _ => p)
          (match exc with | none => -a | some _ => a)) n := by
  cases exc with
  | none =>
      by_cases hn : 0 ≤ n
      · let N : ℕ := n.toNat
        have hN : (N : ℤ) = n := Int.toNat_of_nonneg hn
        rw [← hN]
        exact divisorMode_none_nonneg F p a N
      · have hneg : n < 0 := by omega
        let k : ℕ+ := ⟨(-n).toNat, by
          have hnonneg : 0 ≤ -n := by omega
          have hk : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg hnonneg
          have hpos : (0 : ℤ) < ((-n).toNat : ℤ) := by omega
          exact_mod_cast hpos⟩
        have hk : (k.val : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        have hnk : n = -(k.val : ℤ) := by omega
        rw [hnk]
        exact divisorMode_none_neg F p a k
  | some d =>
      by_cases hn : 0 ≤ n
      · let N : ℕ := n.toNat
        have hN : (N : ℤ) = n := Int.toNat_of_nonneg hn
        rw [← hN]
        exact divisorMode_some_nonneg F d p a N
      · have hneg : n < 0 := by omega
        let k : ℕ+ := ⟨(-n).toNat, by
          have hnonneg : 0 ≤ -n := by omega
          have hk : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg hnonneg
          have hpos : (0 : ℤ) < ((-n).toNat : ℤ) := by omega
          exact_mod_cast hpos⟩
        have hk : (k.val : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        have hnk : n = -(k.val : ℤ) := by omega
        rw [hnk]
        exact divisorMode_some_neg F d p a k

theorem discreteMode_eq (exc : Option (Subalgebra.center ℂ (OrdinaryModeRing F)))
    (p : Polynomial (OrdinaryModeRing F))
    (a : ℕ+ →₀ OrdinaryModeRing F) (n : ℤ) :
    fixedDivisorOrdinaryDiscreteMode F exc p a n =
      let e := exc.elim 0 (fun d => d.val)
      let p' := match exc with | none => p.comp (-Polynomial.X) | some _ => p
      let a' := match exc with | none => -a | some _ => a
      let f := divisorTransformNLP e p' a'
      ∑ i ∈ (f.coeff.support.image (fun j : ℤ => n + j)).filter
          (fun i : ℤ => 0 ≤ i),
        algebraMap ℂ (OrdinaryModeRing F)
            ((((i.toNat.factorial : ℕ) : ℂ))⁻¹) *
          (LaurentPolynomial.T (-i) : OrdinaryModeRing F) * f.coeff (i - n) := by
  rw [discreteMode_eq_nlp F exc p a n]
  exact divisorModeSum_eq_coeff_sum F _ n
-- END
