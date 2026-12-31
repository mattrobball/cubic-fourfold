module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del.api
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.NumberTheory.BernoulliPolynomials
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.NumberTheory.Bernoulli.Polynomials
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.Order

public noncomputable section

open scoped Classical BigOperators
open HahnSeries
namespace HodgeAtoms

variable {H : Type*} [CommRing H] [Algebra ℚ H]

local notation "R0" => LaurentPolynomial H
local notation "LSer" => LaurentSeries (LaurentPolynomial H)
local notation "zR" => (LaurentPolynomial.T (1 : ℤ) : R0)

theorem bernoulli_binomial_transform (m : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range m,
      Polynomial.C (((-1 : ℚ) ^ (m - 1 - j)) * (Nat.choose m j : ℚ)) *
        Polynomial.bernoulli j)
    = Polynomial.C (((-1 : ℚ) ^ (m - 1)) * (m : ℚ)) *
        (1 - Polynomial.X) ^ (m - 1) := by
  classical
  apply Polynomial.eq_of_infinite_eval_eq
  have hset : {x : ℚ |
      (∑ j ∈ Finset.range m,
        Polynomial.C (((-1 : ℚ) ^ (m - 1 - j)) * (Nat.choose m j : ℚ)) *
          Polynomial.bernoulli j).eval x =
      (Polynomial.C (((-1 : ℚ) ^ (m - 1)) * (m : ℚ)) *
        (1 - Polynomial.X) ^ (m - 1)).eval x} = Set.univ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    have hL : (∑ j ∈ Finset.range m,
        ((-1 : ℚ) ^ (m - 1 - j) * (Nat.choose m j : ℚ)) *
          (Polynomial.bernoulli j).eval x) =
        ((-1 : ℚ) ^ (m - 1)) *
          ∑ j ∈ Finset.range m,
            (Nat.choose m j : ℚ) * (Polynomial.bernoulli j).eval (1 - x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j ≤ m - 1 := by
        have := Finset.mem_range.mp hj
        omega
      have hb := Polynomial.bernoulli_eval_one_sub j x
      rw [hb]
      have hpow : (-1 : ℚ) ^ (m - 1) =
          (-1 : ℚ) ^ (m - 1 - j) * (-1 : ℚ) ^ j := by
        rw [← pow_add, show m - 1 - j + j = m - 1 by omega]
      rw [hpow]
      have hsq : (-1 : ℚ) ^ (j * 2) = 1 := by
        rw [show j * 2 = 2 * j by ring, pow_mul]
        norm_num
      ring_nf
      rw [hsq, mul_one]
    rw [hL]
    have hfull : (∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℚ) * (Polynomial.bernoulli j).eval (1 - x)) =
        (Polynomial.bernoulli m).eval ((1 - x) + 1) := by
      rw [Polynomial.bernoulli_eval_add_eq_sum m (1 - x) 1]
      rw [← Finset.sum_range_reflect
        (fun j => (Nat.choose m j : ℚ) * (Polynomial.bernoulli j).eval (1 - x))
        (m + 1)]
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch : Nat.choose m (m - j) = Nat.choose m j := Nat.choose_symm hjle
      simp [hch]
    have hdiff : (∑ j ∈ Finset.range m,
        (Nat.choose m j : ℚ) * (Polynomial.bernoulli j).eval (1 - x)) =
        (m : ℚ) * (1 - x) ^ (m - 1) := by
      have hsucc := Finset.sum_range_succ
        (fun j => (Nat.choose m j : ℚ) * (Polynomial.bernoulli j).eval (1 - x)) m
      rw [hsucc] at hfull
      have hmterm : (Nat.choose m m : ℚ) * (Polynomial.bernoulli m).eval (1 - x) =
          (Polynomial.bernoulli m).eval (1 - x) := by simp
      rw [hmterm] at hfull
      have hstep := Polynomial.bernoulli_eval_one_add m (1 - x)
      rw [show (1 - x) + 1 = 1 + (1 - x) by ring] at hfull
      rw [hstep] at hfull
      rw [add_comm] at hfull
      exact add_left_cancel hfull
    rw [hdiff]
    ring
  rw [hset]
  exact Set.infinite_univ

theorem bernoulli_shift_deriv_identity (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range (n - 1),
      Polynomial.C (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
        ((j + 1 : ℕ) : ℚ)) * Polynomial.bernoulli (j + 1))
    = Polynomial.C ((-1 : ℚ) ^ (n + 1)) * (1 - Polynomial.X) ^ (n - 1) -
        Polynomial.C (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) := by
  classical
  by_cases h1 : n = 1
  · subst n
    simp
  have hn2 : 2 ≤ n := by omega
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  apply Polynomial.eq_of_derivative_eq_of_eval_eq (0 : ℚ)
  · -- derivative equality
    have hderiv_target : Polynomial.derivative
        (Polynomial.C ((-1 : ℚ) ^ (n + 1)) * (1 - Polynomial.X) ^ (n - 1) -
          Polynomial.C (((-1 : ℚ) ^ (n + 1)) / (n : ℚ))) =
        Polynomial.C (((-1 : ℚ) ^ (n + 1)) * (-(n - 1 : ℚ))) *
          (1 - Polynomial.X) ^ (n - 2) := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_C_mul]
      rw [Polynomial.derivative_pow]
      have hd1 : Polynomial.derivative (1 - Polynomial.X : Polynomial ℚ) = -1 := by
        rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X]
        ring
      rw [hd1]
      rw [show n - 1 - 1 = n - 2 by omega]
      rw [sub_zero]
      rw [show (-1 : Polynomial ℚ) = Polynomial.C (-1) by simp]
      rw [show Polynomial.C ((-1 : ℚ) ^ (n + 1)) *
            (Polynomial.C ((n - 1 : ℕ) : ℚ) * (1 - Polynomial.X) ^ (n - 2) *
              Polynomial.C (-1)) =
            Polynomial.C ((-1 : ℚ) ^ (n + 1) * ((n - 1 : ℕ) : ℚ) * (-1)) *
              (1 - Polynomial.X) ^ (n - 2) by
        rw [show Polynomial.C ((-1 : ℚ) ^ (n + 1)) *
              (Polynomial.C ((n - 1 : ℕ) : ℚ) * (1 - Polynomial.X) ^ (n - 2) *
                Polynomial.C (-1)) =
              (Polynomial.C ((-1 : ℚ) ^ (n + 1)) * Polynomial.C ((n - 1 : ℕ) : ℚ) *
                Polynomial.C (-1)) * (1 - Polynomial.X) ^ (n - 2) by ring]
        rw [← Polynomial.C_mul, ← Polynomial.C_mul]]
      have hnm1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        have hcast : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
          exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n))
        linarith
      rw [hnm1]
      congr 1
      ring
    rw [hderiv_target]
    have hT := bernoulli_binomial_transform (n - 1) (by omega)
    rw [map_sum]
    calc
      (∑ j ∈ Finset.range (n - 1),
          Polynomial.derivative
            (Polynomial.C (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
              ((j + 1 : ℕ) : ℚ)) * Polynomial.bernoulli (j + 1)))
          = (∑ j ∈ Finset.range (n - 1),
              Polynomial.C (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ)) *
                Polynomial.bernoulli j) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Polynomial.derivative_C_mul, Polynomial.derivative_bernoulli]
            have hpos : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            have hcast : ((j + 1 : ℕ) : Polynomial ℚ) =
                Polynomial.C ((j + 1 : ℕ) : ℚ) := by simp
            rw [hcast]
            rw [show j + 1 - 1 = j by omega]
            rw [show Polynomial.C (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
                  ((j + 1 : ℕ) : ℚ)) *
                (Polynomial.C ((j + 1 : ℕ) : ℚ) * Polynomial.bernoulli j) =
                Polynomial.C (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
                  ((j + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) *
                  Polynomial.bernoulli j by
              rw [← mul_assoc, ← Polynomial.C_mul]]
            have hc : ((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
                  ((j + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) =
                  ((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) := by
              field_simp [hpos]
            rw [hc]
      _ = (∑ j ∈ Finset.range (n - 1),
              Polynomial.C (((-1 : ℚ) ^ (n - 2 - j)) *
                (Nat.choose (n - 1) j : ℚ)) * Polynomial.bernoulli j) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjle : j ≤ n - 2 := by
              have := Finset.mem_range.mp hj
              omega
            have hpow : (-1 : ℚ) ^ (n - j) = (-1 : ℚ) ^ (n - 2 - j) := by
              rw [show n - j = (n - 2 - j) + 2 by omega, pow_add]
              norm_num
            rw [hpow]
      _ = Polynomial.C (((-1 : ℚ) ^ (n - 2)) * ((n - 1 : ℕ) : ℚ)) *
            (1 - Polynomial.X) ^ (n - 2) := hT
      _ = Polynomial.C (((-1 : ℚ) ^ (n + 1)) * (-(n - 1 : ℚ))) *
            (1 - Polynomial.X) ^ (n - 2) := by
            congr 1
            congr 1
            have hpow : (-1 : ℚ) ^ (n - 2) = - (-1 : ℚ) ^ (n + 1) := by
              have h : n + 1 = (n - 2) + 3 := by omega
              rw [h, pow_add]
              norm_num
            rw [hpow]
            have hnm1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
              have hcast : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
                exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n))
              linarith
            rw [hnm1]
            ring
  · -- value at zero
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.bernoulli_eval_zero]
    have hR0 : (Polynomial.C ((-1 : ℚ) ^ (n + 1)) * (1 - Polynomial.X) ^ (n - 1) -
        Polynomial.C (((-1 : ℚ) ^ (n + 1)) / (n : ℚ))).eval 0 =
        (-1 : ℚ) ^ (n + 1) * (1 - 1 / (n : ℚ)) := by
      simp [Polynomial.eval_sub, Polynomial.eval_pow]
      rw [div_eq_mul_inv]
      ring
    have hTn0 : (∑ j ∈ Finset.range n,
        ((-1 : ℚ) ^ (n - 1 - j)) * (Nat.choose n j : ℚ) * bernoulli j) =
        (-1 : ℚ) ^ (n - 1) * (n : ℚ) := by
      have h := congrArg (Polynomial.eval 0) (bernoulli_binomial_transform n hn)
      rw [Polynomial.eval_finsetSum] at h
      simp only [Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.bernoulli_eval_zero] at h
      simpa [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X] using h
    let g : ℕ → ℚ := fun k =>
      (-1 : ℚ) ^ (n - 1 - k) * (Nat.choose n k : ℚ) * bernoulli k
    have hsum_term : (∑ j ∈ Finset.range (n - 1),
        ((-1 : ℚ) ^ (n - j) * (Nat.choose (n - 1) j : ℚ) /
          ((j + 1 : ℕ) : ℚ)) * bernoulli (j + 1))
        = (1 / (n : ℚ)) * (∑ j ∈ Finset.range (n - 1), g (j + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ n - 2 := by
        have := Finset.mem_range.mp hj
        omega
      dsimp [g]
      have hsign : (-1 : ℚ) ^ (n - j) = (-1 : ℚ) ^ (n - 1 - (j + 1)) := by
        rw [show n - j = (n - 1 - (j + 1)) + 2 by omega, pow_add]
        norm_num
      have hchoose : ((Nat.choose (n - 1) j : ℚ) / ((j + 1 : ℕ) : ℚ)) =
          (Nat.choose n (j + 1) : ℚ) / (n : ℚ) := by
        have h1 := Nat.choose_mul_succ_eq (n - 1) j
        rw [Nat.sub_add_cancel hn] at h1
        have h2 := Nat.choose_succ_right_eq n j
        have hnat : Nat.choose (n - 1) j * n = Nat.choose n (j + 1) * (j + 1) :=
          h1.trans h2.symm
        have hcast : (Nat.choose (n - 1) j : ℚ) * (n : ℚ) =
            (Nat.choose n (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
          exact_mod_cast hnat
        have hpos : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hpos, hnq]
        simpa [mul_comm, mul_left_comm, mul_assoc] using hcast
      rw [hsign]
      rw [mul_div_assoc, hchoose]
      field_simp [hnq]
    have hsum_shift : (∑ j ∈ Finset.range (n - 1), g (j + 1)) =
        (∑ k ∈ Finset.range n, g k) - g 0 := by
      have hn_eq : n = (n - 1) + 1 := by omega
      have hsucc : (∑ k ∈ Finset.range n, g k) =
          g 0 + ∑ j ∈ Finset.range (n - 1), g (j + 1) := by
        have h := Finset.sum_range_succ' g (n - 1)
        rw [← hn_eq] at h
        rw [add_comm] at h
        exact h
      linarith
    have hsumg : (∑ k ∈ Finset.range n, g k) = (-1 : ℚ) ^ (n - 1) * (n : ℚ) := by
      simpa [g] using hTn0
    have hg0 : g 0 = (-1 : ℚ) ^ (n - 1) := by
      dsimp [g]
      simp
    have hsign2 : (-1 : ℚ) ^ (n + 1) = (-1 : ℚ) ^ (n - 1) := by
      rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
      norm_num
    rw [hsum_term, hsum_shift, hsumg, hg0, hR0, hsign2]
    field_simp [hnq]

theorem bernoulli_shift_identity (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range (n - 1),
      Polynomial.C (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
        (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) *
        (Polynomial.bernoulli (j + 2) - Polynomial.C (bernoulli (j + 2))))
    = Polynomial.C (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) *
        ((1 - Polynomial.X) - (1 - Polynomial.X) ^ n) := by
  classical
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  apply Polynomial.eq_of_derivative_eq_of_eval_eq (0 : ℚ)
  · have hd1 : Polynomial.derivative (1 - Polynomial.X : Polynomial ℚ) = -1 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X]
      ring
    have hderiv_L : Polynomial.derivative
        (∑ j ∈ Finset.range (n - 1),
          Polynomial.C (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
            (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) *
            (Polynomial.bernoulli (j + 2) - Polynomial.C (bernoulli (j + 2)))) =
        (∑ j ∈ Finset.range (n - 1),
          Polynomial.C (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
            ((j + 1 : ℕ) : ℚ)) * Polynomial.bernoulli (j + 1)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_C,
        sub_zero]
      rw [Polynomial.derivative_bernoulli]
      rw [show j + 2 - 1 = j + 1 by omega]
      have hpos1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hpos2 : ((j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hcast2 : ((j + 2 : ℕ) : Polynomial ℚ) =
          Polynomial.C ((j + 2 : ℕ) : ℚ) := by
        rw [Polynomial.C_eq_natCast]
      rw [hcast2]
      rw [show Polynomial.C (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
            (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) *
          (Polynomial.C ((j + 2 : ℕ) : ℚ) * Polynomial.bernoulli (j + 1)) =
          Polynomial.C (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
            (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ)) * ((j + 2 : ℕ) : ℚ)) *
            Polynomial.bernoulli (j + 1) by
        rw [← mul_assoc, ← Polynomial.C_mul]]
      have hc : ((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
            (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ)) * ((j + 2 : ℕ) : ℚ) =
            ((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
              ((j + 1 : ℕ) : ℚ) := by
        field_simp [hpos1, hpos2]
      rw [hc]
    have hderiv_R : Polynomial.derivative
        (Polynomial.C (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) *
          ((1 - Polynomial.X) - (1 - Polynomial.X) ^ n)) =
        Polynomial.C (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) *
            ((-1 : Polynomial ℚ) -
              (Polynomial.C ((n : ℚ)) * (1 - Polynomial.X) ^ (n - 1) * (-1))) := by
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_pow,
        hd1]
    rw [hderiv_L, hderiv_R, bernoulli_shift_deriv_identity n hn]
    have hs : (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) * (n : ℚ) = (-1 : ℚ) ^ (n + 1) := by
      field_simp [hnq]
    have hring : Polynomial.C (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) *
          (-1 - Polynomial.C ((n : ℚ)) * (1 - Polynomial.X) ^ (n - 1) * (-1)) =
        Polynomial.C (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) * (-1) +
          (Polynomial.C (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) *
            Polynomial.C ((n : ℚ))) * (1 - Polynomial.X) ^ (n - 1) := by
      ring
    rw [hring]
    rw [show Polynomial.C (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) * (-1 : Polynomial ℚ) =
        - Polynomial.C (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) by ring]
    rw [← Polynomial.C_mul]
    rw [hs]
    ring
  · rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.bernoulli_eval_zero]
    simp

/-- Evaluation at `a` of the polynomial shift identity for the Bernoulli polynomials. -/
theorem aeval_bernoulli_shift_identity (a : R0) (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range (n - 1),
      algebraMap ℚ R0 (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
        (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) *
        (Polynomial.aeval a (Polynomial.bernoulli (j + 2)) -
          algebraMap ℚ R0 (bernoulli (j + 2))))
    = algebraMap ℚ R0 (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) *
        ((1 - a) - (1 - a) ^ n) := by
  have h := bernoulli_shift_identity n hn
  have hEval := congrArg (Polynomial.aeval a) h
  have hL : Polynomial.aeval a
      (∑ j ∈ Finset.range (n - 1),
        Polynomial.C (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
          (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) *
          (Polynomial.bernoulli (j + 2) - Polynomial.C (bernoulli (j + 2)))) =
      (∑ j ∈ Finset.range (n - 1),
        algebraMap ℚ R0 (((-1 : ℚ) ^ (n - j)) * (Nat.choose (n - 1) j : ℚ) /
          (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) *
          (Polynomial.aeval a (Polynomial.bernoulli (j + 2)) -
            algebraMap ℚ R0 (bernoulli (j + 2)))) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_C]
  have hR : Polynomial.aeval a
      (Polynomial.C (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) *
        ((1 - Polynomial.X) - (1 - Polynomial.X) ^ n)) =
      algebraMap ℚ R0 (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) *
        ((1 - a) - (1 - a) ^ n) := by
    rw [map_mul, Polynomial.aeval_C]
    simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]
  rw [hL, hR] at hEval
  exact hEval

end HodgeAtoms
