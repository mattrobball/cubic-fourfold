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
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_shift_basic
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_shift_pow
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_shift_bernoulli

public noncomputable section

open scoped Classical BigOperators
open HahnSeries
namespace HodgeAtoms

variable {H : Type*} [CommRing H] [Algebra ℚ H]

local notation "R0" => LaurentPolynomial H
local notation "LSer" => LaurentSeries (LaurentPolynomial H)
local notation "zR" => (LaurentPolynomial.T (1 : ℤ) : R0)

/-- The Bernoulli shift relation for the logarithm of `Del_e/Del_0`. -/
theorem scalarRatioExponent_sub_shift (e : R0) :
    scalarRatioExponent e - (scalarRatioExponent e).subst shiftSubst =
      PowerSeries.C (1 - e * LaurentPolynomial.T (-1 : ℤ)) * logOneAdd zR -
        logOneAdd (zR - e) := by
  classical
  let a : R0 := e * LaurentPolynomial.T (-1 : ℤ)
  have hza : zR * (e * LaurentPolynomial.T (-1 : ℤ)) = e := by
    rw [show zR * (e * LaurentPolynomial.T (-1 : ℤ)) =
        e * (zR * LaurentPolynomial.T (-1 : ℤ)) by ring,
      show zR * LaurentPolynomial.T (-1 : ℤ) = 1 from laurentT_one_mul_neg_one,
      mul_one]
  have hsub : zR - e = zR * (1 - a) := by
    dsimp [a]
    rw [mul_sub, mul_one, hza]
  apply PowerSeries.ext
  intro n
  by_cases hn0 : n = 0
  · subst n
    rw [map_sub, map_sub, PowerSeries.coeff_C_mul, logOneAdd_coeff,
      logOneAdd_coeff]
    have h0 : PowerSeries.coeff 0 (scalarRatioExponent e) = 0 := by
      rw [scalarRatioExponent_coeff]
      simp
    have h0s : PowerSeries.coeff 0
        ((scalarRatioExponent e).subst (shiftSubst (H := H))) = 0 := by
      rw [PowerSeries.coeff_subst_eq_sum_range (scalarRatioExponent e)
        (shiftSubst_constantCoeff (H := H)) 0]
      simp [h0]
    rw [h0, h0s, sub_self]
    simp
  · have hn : 1 ≤ n := by omega
    -- left side as a sum
    have hsubst_coeff :
        PowerSeries.coeff n ((scalarRatioExponent e).subst (shiftSubst (H := H))) =
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k (scalarRatioExponent e) *
              PowerSeries.coeff n ((shiftSubst (H := H)) ^ k) := by
      rw [PowerSeries.coeff_subst_eq_sum_range (scalarRatioExponent e)
        (shiftSubst_constantCoeff (H := H)) n]
      apply Finset.sum_congr rfl
      intro k hk
      rw [smul_eq_mul]
    have hpow_n : PowerSeries.coeff n ((shiftSubst (H := H)) ^ n) = 1 := by
      rw [shiftSubst_pow_coeff n n (by omega)]
      rw [if_neg (by omega : ¬ n < n)]
      rw [show n - n = 0 by omega]
      simp
    have hL_left : PowerSeries.coeff n (scalarRatioExponent e) -
        PowerSeries.coeff n ((scalarRatioExponent e).subst (shiftSubst (H := H))) =
        - (∑ j ∈ Finset.range (n - 1),
            PowerSeries.coeff (j + 1) (scalarRatioExponent e) *
              PowerSeries.coeff n ((shiftSubst (H := H)) ^ (j + 1))) := by
      rw [hsubst_coeff, Finset.sum_range_succ]
      have hfn : PowerSeries.coeff n (scalarRatioExponent e) *
          PowerSeries.coeff n ((shiftSubst (H := H)) ^ n) =
          PowerSeries.coeff n (scalarRatioExponent e) := by
        rw [hpow_n, mul_one]
      rw [hfn]
      have hn_eq : n = (n - 1) + 1 := by omega
      have hsucc := Finset.sum_range_succ'
        (fun k => PowerSeries.coeff k (scalarRatioExponent e) *
          PowerSeries.coeff n ((shiftSubst (H := H)) ^ k)) (n - 1)
      rw [← hn_eq] at hsucc
      have hf0 : PowerSeries.coeff 0 (scalarRatioExponent e) *
          PowerSeries.coeff n ((shiftSubst (H := H)) ^ 0) = 0 := by
        have hzero : PowerSeries.coeff 0 (scalarRatioExponent e) = 0 := by
          rw [scalarRatioExponent_coeff]
          simp
        rw [hzero, zero_mul]
      rw [hsucc, hf0, add_zero]
      ring
    have hsum_eq :
        (∑ j ∈ Finset.range (n - 1),
            PowerSeries.coeff (j + 1) (scalarRatioExponent e) *
              PowerSeries.coeff n ((shiftSubst (H := H)) ^ (j + 1))) =
          LaurentPolynomial.T (n : ℤ) *
            (∑ j ∈ Finset.range (n - 1),
              algebraMap ℚ R0 (((-1 : ℚ) ^ (n - (j + 1))) *
                  (Nat.choose (n - 1) j : ℚ) /
                (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) *
                (Polynomial.aeval a (Polynomial.bernoulli (j + 2)) -
                  algebraMap ℚ R0 (bernoulli (j + 2)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ n - 2 := by
        have := Finset.mem_range.mp hj
        omega
      have hk1 : j + 1 ≠ 0 := by omega
      have hkn : ¬ n < j + 1 := by omega
      have hle : j + 1 ≤ n := by omega
      rw [scalarRatioExponent_coeff e (j + 1), if_neg hk1,
        show j + 1 + 1 = j + 2 by omega,
        shiftSubst_pow_coeff (j + 1) n (by omega), if_neg hkn,
        show j + 1 - 1 = j by omega]
      rw [show ((-1 : R0) ^ (n - (j + 1))) =
          algebraMap ℚ R0 ((-1 : ℚ) ^ (n - (j + 1))) by
        rw [show (-1 : R0) = algebraMap ℚ R0 (-1) by simp, ← map_pow]]
      rw [show (Nat.choose (n - 1) j : R0) =
          algebraMap ℚ R0 ((Nat.choose (n - 1) j : ℚ)) by simp]
      have hTprod : (LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) : R0) *
          (LaurentPolynomial.T ((n - (j + 1) : ℕ) : ℤ) : R0) =
          (LaurentPolynomial.T (n : ℤ) : R0) := by
        rw [← LaurentPolynomial.T_add]
        congr 1
        rw [show ((j + 1 : ℕ) : ℤ) + ((n - (j + 1) : ℕ) : ℤ) = (n : ℤ) by
          rw [Nat.cast_sub hle]
          ring]
      have hscalar :
          algebraMap ℚ R0 ((((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))⁻¹) *
              algebraMap ℚ R0 ((-1 : ℚ) ^ (n - (j + 1))) *
              algebraMap ℚ R0 ((Nat.choose (n - 1) j : ℚ)) =
            algebraMap ℚ R0 (((-1 : ℚ) ^ (n - (j + 1))) *
              (Nat.choose (n - 1) j : ℚ) /
              (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) := by
        rw [← map_mul, ← map_mul]
        congr 1
        rw [div_eq_mul_inv]
        ring
      calc
        (algebraMap ℚ R0 ((((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))⁻¹) *
              (LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) : R0) *
                (Polynomial.aeval a (Polynomial.bernoulli (j + 2)) -
                  algebraMap ℚ R0 (bernoulli (j + 2)))) *
            (algebraMap ℚ R0 ((-1 : ℚ) ^ (n - (j + 1))) *
              algebraMap ℚ R0 ((Nat.choose (n - 1) j : ℚ)) *
                (LaurentPolynomial.T ((n - (j + 1) : ℕ) : ℤ) : R0))
            = (algebraMap ℚ R0 ((((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))⁻¹) *
                algebraMap ℚ R0 ((-1 : ℚ) ^ (n - (j + 1))) *
                algebraMap ℚ R0 ((Nat.choose (n - 1) j : ℚ)) *
                ((LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) : R0) *
                  (LaurentPolynomial.T ((n - (j + 1) : ℕ) : ℤ) : R0))) *
                (Polynomial.aeval a (Polynomial.bernoulli (j + 2)) -
                  algebraMap ℚ R0 (bernoulli (j + 2))) := by ring
        _ = (algebraMap ℚ R0 (((-1 : ℚ) ^ (n - (j + 1))) *
                (Nat.choose (n - 1) j : ℚ) /
                (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) *
                (LaurentPolynomial.T (n : ℤ) : R0)) *
                (Polynomial.aeval a (Polynomial.bernoulli (j + 2)) -
                  algebraMap ℚ R0 (bernoulli (j + 2))) := by
            rw [hscalar, hTprod]
        _ = (LaurentPolynomial.T (n : ℤ) : R0) *
              (algebraMap ℚ R0 (((-1 : ℚ) ^ (n - (j + 1))) *
                  (Nat.choose (n - 1) j : ℚ) /
                  (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) *
                (Polynomial.aeval a (Polynomial.bernoulli (j + 2)) -
                  algebraMap ℚ R0 (bernoulli (j + 2)))) := by ring
    have hsum_neg :
        - (∑ j ∈ Finset.range (n - 1),
            algebraMap ℚ R0 (((-1 : ℚ) ^ (n - (j + 1))) *
                (Nat.choose (n - 1) j : ℚ) /
              (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) *
              (Polynomial.aeval a (Polynomial.bernoulli (j + 2)) -
                algebraMap ℚ R0 (bernoulli (j + 2)))) =
          (∑ j ∈ Finset.range (n - 1),
            algebraMap ℚ R0 (((-1 : ℚ) ^ (n - j)) *
                (Nat.choose (n - 1) j : ℚ) /
              (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) *
              (Polynomial.aeval a (Polynomial.bernoulli (j + 2)) -
                algebraMap ℚ R0 (bernoulli (j + 2)))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ n - 2 := by
        have := Finset.mem_range.mp hj
        omega
      have hpow : (-1 : ℚ) ^ (n - j) = - (-1 : ℚ) ^ (n - (j + 1)) := by
        rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]
        ring
      rw [hpow]
      have hr : (- (-1 : ℚ) ^ (n - (j + 1)) * (Nat.choose (n - 1) j : ℚ) /
          (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) =
          - (((-1 : ℚ) ^ (n - (j + 1)) * (Nat.choose (n - 1) j : ℚ) /
          (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ)))) := by ring
      rw [hr, map_neg]
      ring
    have hL :
        PowerSeries.coeff n (scalarRatioExponent e) -
            PowerSeries.coeff n ((scalarRatioExponent e).subst (shiftSubst (H := H))) =
          LaurentPolynomial.T (n : ℤ) *
            (∑ j ∈ Finset.range (n - 1),
              algebraMap ℚ R0 (((-1 : ℚ) ^ (n - j)) *
                  (Nat.choose (n - 1) j : ℚ) /
                (((j + 1 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ))) *
                (Polynomial.aeval a (Polynomial.bernoulli (j + 2)) -
                  algebraMap ℚ R0 (bernoulli (j + 2)))) := by
      rw [hL_left, hsum_eq]
      rw [← hsum_neg]
      ring
    have hR_coeff : PowerSeries.coeff n
        (PowerSeries.C (1 - e * LaurentPolynomial.T (-1 : ℤ)) * logOneAdd zR -
          logOneAdd (zR - e)) =
        LaurentPolynomial.T (n : ℤ) *
          (algebraMap ℚ R0 (((-1 : ℚ) ^ (n + 1)) / (n : ℚ)) *
            ((1 - a) - (1 - a) ^ n)) := by
      change PowerSeries.coeff n
        (PowerSeries.C (1 - a) * logOneAdd zR - logOneAdd (zR - e)) = _
      rw [map_sub, PowerSeries.coeff_C_mul, logOneAdd_coeff, logOneAdd_coeff,
        if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 0)]
      rw [laurentT_one_pow n, hsub, mul_pow, laurentT_one_pow n]
      ring
    rw [map_sub, hL, hR_coeff]
    rw [aeval_bernoulli_shift_identity a n hn]

end HodgeAtoms
