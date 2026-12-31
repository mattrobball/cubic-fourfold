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

public noncomputable section

open scoped Classical BigOperators
open HahnSeries
namespace HodgeAtoms

variable {H : Type*} [CommRing H] [Algebra ℚ H]

local notation "R0" => LaurentPolynomial H
local notation "LSer" => LaurentSeries (LaurentPolynomial H)
local notation "zR" => (LaurentPolynomial.T (1 : ℤ) : R0)

theorem powFactor_logOneAdd (e : R0) :
    PowerSeries.logOf (powFactor e) =
      PowerSeries.C (e * LaurentPolynomial.T (-1 : ℤ)) * logOneAdd zR := by
  let F := powFactor e
  have hF : PowerSeries.constantCoeff F = 1 := powFactor_constantCoeff e
  let s : ℕ → R0 := fun n =>
    if n = 0 then 0
    else algebraMap ℚ R0 ((-1 : ℚ) ^ (n + 1)) * e *
      LaurentPolynomial.T ((n - 1 : ℕ) : ℤ)
  have hlog_eq : PowerSeries.logOf F = PowerSeries.mk fun n => (n : ℚ)⁻¹ • s n := by
    rw [PowerSeries.logOf_eq_mk_iff hF s]
    have hD : (1 + PowerSeries.C zR * PowerSeries.X) * PowerSeries.derivative F =
        PowerSeries.C e * F := by
      have hprod : (1 + PowerSeries.C zR * PowerSeries.X) * PowerSeries.derivative F =
          PowerSeries.derivative F +
            PowerSeries.C zR * (PowerSeries.X * PowerSeries.derivative F) := by
        ring
      apply PowerSeries.ext
      intro n
      rw [hprod, map_add, PowerSeries.coeff_C_mul]
      cases n with
      | zero =>
          rw [PowerSeries.coeff_derivative]
          have h0 : PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.derivative F) = 0 := by
            rw [PowerSeries.coeff_mul]
            simp [PowerSeries.coeff_X]
          rw [h0, mul_zero, add_zero]
          rw [show ((0 : ℕ) : R0) + 1 = (1 : R0) by push_cast; ring]
          rw [mul_one, show (0 : ℕ) + 1 = 1 from rfl, PowerSeries.coeff_C_mul]
          dsimp [F]
          rw [powFactor_coeff, powFactor_coeff]
          have hfall1 : fallingCoeff e ((1 : ℕ) : ℤ) 1 = e := by
            have h := fallingCoeff_self_succ e 0
            simpa using h
          have hrat1 : ratInvFact (H := H) 1 = 1 := by
            have h := ratInvFact_succ_mul (H := H) 0
            simpa using h
          simp [hfall1, hrat1]
      | succ n =>
          rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
          dsimp [F]
          rw [powFactor_coeff, powFactor_coeff]
          rw [fallingCoeff_self_succ e (n + 1)]
          have hrat := ratInvFact_succ_mul (H := H) (n + 1)
          have hcast : (((n + 1 : ℕ) : R0) + 1) = (((n + 1 + 1 : ℕ) : R0)) := by
            push_cast
            ring
          rw [show ((n : R0) + 1) = (((n + 1 : ℕ) : R0)) by push_cast; ring]
          rw [hcast]
          rw [show ratInvFact (H := H) (n + 1 + 1) *
                ((e - ((n + 1 : ℕ) : R0) * zR) *
                  fallingCoeff e ((n + 1 : ℕ) : ℤ) (n + 1)) *
                (((n + 1 + 1 : ℕ) : R0)) =
              (ratInvFact (H := H) (n + 1 + 1) *
                (((n + 1 + 1 : ℕ) : R0))) *
                ((e - ((n + 1 : ℕ) : R0) * zR) *
                  fallingCoeff e ((n + 1 : ℕ) : ℤ) (n + 1)) by ring]
          rw [← hrat]
          ring
    let sShift : PowerSeries R0 := PowerSeries.mk fun n => s (n + 1)
    have hsShift_coeff : ∀ n, PowerSeries.coeff n sShift =
        algebraMap ℚ R0 ((-1 : ℚ) ^ n) * e *
          LaurentPolynomial.T ((n : ℕ) : ℤ) := by
      intro n
      dsimp [sShift]
      rw [PowerSeries.coeff_mk]
      dsimp [s]
      have hsign : ((-1 : ℚ) ^ (n + 1 + 1)) = (-1 : ℚ) ^ n := by
        rw [show n + 1 + 1 = n + 2 by omega, pow_add]
        norm_num
      rw [hsign]
    have hsShift_mul_oneAdd :
        (1 + PowerSeries.C zR * PowerSeries.X) * sShift = PowerSeries.C e := by
      have hprod : (1 + PowerSeries.C zR * PowerSeries.X) * sShift =
          sShift + PowerSeries.C zR * (PowerSeries.X * sShift) := by
        ring
      apply PowerSeries.ext
      intro n
      rw [hprod, map_add, PowerSeries.coeff_C_mul]
      cases n with
      | zero =>
          simp [hsShift_coeff, PowerSeries.coeff_C]
      | succ n =>
          rw [PowerSeries.coeff_succ_X_mul]
          rw [hsShift_coeff, hsShift_coeff]
          have hT : (LaurentPolynomial.T ((n : ℕ) : ℤ) : R0) * zR =
              (LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) : R0) := by
            rw [show zR = (LaurentPolynomial.T (1 : ℤ) : R0) from rfl,
              ← LaurentPolynomial.T_add]
            rw [show ((n : ℤ) + (1 : ℤ)) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl]
          have hsign : algebraMap ℚ R0 ((-1 : ℚ) ^ (n + 1)) =
              - algebraMap ℚ R0 ((-1 : ℚ) ^ n) := by
            rw [pow_succ]
            simp
          rw [show PowerSeries.coeff (n + 1) (PowerSeries.C e) = 0 by
            simp [PowerSeries.coeff_C]]
          rw [show (algebraMap ℚ R0 ((-1 : ℚ) ^ (n + 1)) * e *
                LaurentPolynomial.T ((n + 1 : ℕ) : ℤ)) +
              zR * (algebraMap ℚ R0 ((-1 : ℚ) ^ n) * e *
                LaurentPolynomial.T ((n : ℕ) : ℤ)) =
              algebraMap ℚ R0 ((-1 : ℚ) ^ (n + 1)) * e *
                LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) +
              algebraMap ℚ R0 ((-1 : ℚ) ^ n) * e *
                (zR * LaurentPolynomial.T ((n : ℕ) : ℤ)) by ring]
          rw [show zR * LaurentPolynomial.T ((n : ℕ) : ℤ) = zR *
              (LaurentPolynomial.T ((n : ℕ) : ℤ) : R0) from rfl]
          have hT' : zR * (LaurentPolynomial.T ((n : ℕ) : ℤ) : R0) =
              (LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) : R0) := by
            rw [mul_comm]
            exact hT
          rw [hT', hsign]
          ring
    let H' : PowerSeries R0 := PowerSeries.derivative F - sShift * F
    have hHmul : (1 + PowerSeries.C zR * PowerSeries.X) * H' = 0 := by
      dsimp [H']
      rw [mul_sub, hD, ← mul_assoc, hsShift_mul_oneAdd, sub_self]
    have hHcoeff : ∀ n, PowerSeries.coeff n H' = 0 := by
      intro n
      induction n with
      | zero =>
          have hprod : (1 + PowerSeries.C zR * PowerSeries.X) * H' =
              H' + PowerSeries.C zR * (PowerSeries.X * H') := by ring
          have h0 := congrArg (fun g : PowerSeries R0 => PowerSeries.coeff 0 g) hHmul
          rw [hprod, map_add, PowerSeries.coeff_C_mul] at h0
          have h0X : PowerSeries.coeff 0 (PowerSeries.X * H') = 0 := by
            rw [PowerSeries.coeff_mul]
            simp [PowerSeries.coeff_X]
          rw [h0X, mul_zero, add_zero] at h0
          simpa using h0
      | succ n ih =>
          have hprod : (1 + PowerSeries.C zR * PowerSeries.X) * H' =
              H' + PowerSeries.C zR * (PowerSeries.X * H') := by ring
          have h0 := congrArg (fun g : PowerSeries R0 => PowerSeries.coeff (n + 1) g) hHmul
          rw [hprod, map_add, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_succ_X_mul] at h0
          rw [ih, mul_zero, add_zero] at h0
          simpa using h0
    have hH : H' = 0 := by
      apply PowerSeries.ext
      intro n
      rw [hHcoeff n]
      simp
    have hderiv_eq : sShift * F = PowerSeries.derivative F := by
      dsimp [H'] at hH
      exact (sub_eq_zero.mp hH).symm
    simpa [sShift] using hderiv_eq
  have hcoeff_eq : PowerSeries.mk (fun n => (n : ℚ)⁻¹ • s n) =
      PowerSeries.C (e * LaurentPolynomial.T (-1 : ℤ)) * logOneAdd zR := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, logOneAdd_coeff]
    cases n with
    | zero =>
        simp [s]
    | succ n =>
        rw [if_neg (Nat.succ_ne_zero n)]
        have hs : s (n + 1) =
            algebraMap ℚ R0 ((-1 : ℚ) ^ (n + 1 + 1)) * e *
              LaurentPolynomial.T ((n : ℕ) : ℤ) := by
          dsimp [s]
        rw [hs]
        rw [laurentT_one_pow (n + 1)]
        rw [Algebra.smul_def]
        have hT : (e * LaurentPolynomial.T (-1 : ℤ)) *
            (LaurentPolynomial.T (((n + 1 : ℕ) : ℤ)) : R0) =
            e * LaurentPolynomial.T ((n : ℕ) : ℤ) := by
          rw [mul_assoc, ← LaurentPolynomial.T_add]
          rw [show (-1 : ℤ) + (((n + 1 : ℕ) : ℤ)) = (n : ℤ) by push_cast; ring]
        have hL : algebraMap ℚ R0 ((n + 1 : ℕ) : ℚ)⁻¹ *
              (algebraMap ℚ R0 ((-1 : ℚ) ^ (n + 1 + 1)) * e *
                LaurentPolynomial.T ((n : ℕ) : ℤ)) =
            algebraMap ℚ R0 ((-1 : ℚ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℚ)) * e *
              LaurentPolynomial.T ((n : ℕ) : ℤ) := by
          have hmul : algebraMap ℚ R0 (((n + 1 : ℕ) : ℚ)⁻¹ *
                ((-1 : ℚ) ^ (n + 1 + 1))) =
              algebraMap ℚ R0 ((-1 : ℚ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℚ)) := by
            congr 1
            rw [div_eq_mul_inv, mul_comm]
          rw [← hmul, map_mul]
          ring
        rw [hL]
        rw [show (e * LaurentPolynomial.T (-1 : ℤ)) *
             ((LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) : R0) *
                algebraMap ℚ R0 ((-1 : ℚ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℚ))) =
            algebraMap ℚ R0 ((-1 : ℚ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℚ)) * e *
              ((LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) : R0) *
                LaurentPolynomial.T (-1 : ℤ)) by ring]
        have hT2 : (LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) : R0) *
            LaurentPolynomial.T (-1 : ℤ) = LaurentPolynomial.T ((n : ℕ) : ℤ) := by
          rw [← LaurentPolynomial.T_add]
          rw [show (((n + 1 : ℕ) : ℤ)) + (-1 : ℤ) = (n : ℤ) by push_cast; ring]
        rw [hT2]
  change PowerSeries.logOf F =
    PowerSeries.C (e * LaurentPolynomial.T (-1 : ℤ)) * logOneAdd zR
  rw [hlog_eq, hcoeff_eq]

theorem powFactor_eq_exp (e : R0) :
    powFactor e =
      (PowerSeries.exp R0).subst
        (PowerSeries.C (e * LaurentPolynomial.T (-1 : ℤ)) * logOneAdd zR) := by
  have h := PowerSeries.subst_exp_logOf (powFactor_constantCoeff e)
  rw [powFactor_logOneAdd e] at h
  exact h.symm

theorem shiftSubst_pow_coeff (k n : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff n (shiftSubst ^ k) =
      if n < k then 0
      else ((-1 : R0) ^ (n - k) * (Nat.choose (n - 1) (k - 1) : R0)) *
        LaurentPolynomial.T ((n - k : ℕ) : ℤ) := by
  classical
  have hkpos : 0 < k := hk
  let U : PowerSeries R0 :=
    PowerSeries.rescale (-zR) (↑(PowerSeries.invOneSubPow R0 k) : PowerSeries R0)
  have hresOne : PowerSeries.rescale (-zR) (1 - PowerSeries.X : PowerSeries R0) =
      oneAdd zR := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_rescale]
    cases n with
    | zero => simp [oneAdd_coeff]
    | succ n =>
        cases n with
        | zero => simp [oneAdd_coeff, PowerSeries.coeff_X]
        | succ n =>
            rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X,
              if_neg (by omega : n + 1 + 1 ≠ 0),
              if_neg (by omega : n + 1 + 1 ≠ 1)]
            simp [oneAdd_coeff]
  have hUunit : (oneAdd zR) ^ k * U = 1 := by
    have hu : (↑(PowerSeries.invOneSubPow R0 k) : PowerSeries R0) *
        (↑(PowerSeries.invOneSubPow R0 k)⁻¹ : PowerSeries R0) = 1 :=
      (PowerSeries.invOneSubPow R0 k).val_inv
    have hmap := congrArg (PowerSeries.rescale (-zR)) hu
    have h1 : PowerSeries.rescale (-zR) (↑(PowerSeries.invOneSubPow R0 k)⁻¹) =
        (oneAdd zR) ^ k := by
      change PowerSeries.rescale (-zR) (PowerSeries.invOneSubPow R0 k).inv = _
      rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, map_pow, hresOne]
    rw [map_mul, h1, map_one] at hmap
    rw [mul_comm]
    exact hmap
  have hpowker : shiftSubst ^ k * (oneAdd zR) ^ k = PowerSeries.X ^ k := by
    rw [← mul_pow, shiftSubst_mul_oneAdd]
  have hshiftpow : shiftSubst ^ k = PowerSeries.X ^ k * U := by
    calc shiftSubst ^ k = shiftSubst ^ k * 1 := by rw [mul_one]
      _ = shiftSubst ^ k * ((oneAdd zR) ^ k * U) := by rw [hUunit]
      _ = (shiftSubst ^ k * (oneAdd zR) ^ k) * U := by ring
      _ = PowerSeries.X ^ k * U := by rw [hpowker]
  by_cases hn : n < k
  · rw [if_pos hn]
    exact PowerSeries.coeff_pow_eq_zero_of_lt shiftSubst_constantCoeff hn
  · rw [if_neg hn]
    rw [hshiftpow]
    have hn_eq : n = (n - k) + k := by omega
    have hXcoeff : PowerSeries.coeff n (PowerSeries.X ^ k * U) =
        PowerSeries.coeff (n - k) U := by
      have h := PowerSeries.coeff_X_pow_mul U k (n - k)
      rwa [← hn_eq] at h
    rw [hXcoeff]
    have hcoeffU : PowerSeries.coeff (n - k) U =
        (-zR) ^ (n - k) * (Nat.choose (n - 1) (k - 1) : R0) := by
      dsimp [U]
      rw [PowerSeries.coeff_rescale]
      change (-zR) ^ (n - k) * PowerSeries.coeff (n - k)
        (PowerSeries.invOneSubPow R0 k).val =
          (-zR) ^ (n - k) * (Nat.choose (n - 1) (k - 1) : R0)
      have hval := PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos
        (S := R0) (d := k) hkpos
      rw [hval, PowerSeries.coeff_mk]
      have harg : k - 1 + (n - k) = n - 1 := by omega
      rw [harg]
    rw [hcoeffU]
    have hneg : (-zR) ^ (n - k) =
        (-1 : R0) ^ (n - k) * (LaurentPolynomial.T ((n - k : ℕ) : ℤ) : R0) := by
      rw [show (-zR) = (-1 : R0) * zR by ring, mul_pow, laurentT_one_pow]
    rw [hneg]
    ring

end HodgeAtoms
