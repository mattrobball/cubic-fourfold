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

theorem laurentT_one_pow (k : ℕ) : zR ^ k = (LaurentPolynomial.T (k : ℤ) : R0) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, ← LaurentPolynomial.T_add]
      rw [show ((k : ℤ) + (1 : ℤ)) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl]

/-- `log(1 + c X)` as a formal power series. -/
def logOneAdd (c : R0) : PowerSeries R0 :=
  PowerSeries.rescale c (PowerSeries.log R0)

/-- `1 + c X`. -/
def oneAdd (c : R0) : PowerSeries R0 :=
  1 + PowerSeries.C c * PowerSeries.X

/-- Substitution `X ↦ X / (1 + z X)`, corresponding to the shift `L ↦ L + z`. -/
def shiftSubst : PowerSeries R0 :=
  PowerSeries.mk fun n =>
    if n = 0 then 0
    else (-1 : R0) ^ (n - 1) * LaurentPolynomial.T ((n - 1 : ℕ) : ℤ)

/-- The formal power factor `(1 + z X)^{e/z}` in coordinates `X = L⁻¹`, written
with falling products. -/
def powFactor (e : R0) : PowerSeries R0 :=
  PowerSeries.mk fun m => ratInvFact (H := H) m * fallingCoeff e m m

theorem logOneAdd_constantCoeff (c : R0) :
    PowerSeries.constantCoeff (logOneAdd c) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold logOneAdd
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_log]
  simp

theorem logOneAdd_coeff (c : R0) (n : ℕ) :
    PowerSeries.coeff n (logOneAdd c) =
      if n = 0 then 0
      else c ^ n * algebraMap ℚ R0 ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) := by
  unfold logOneAdd
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_log]
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn, mul_zero]
  · rw [if_neg hn, if_neg hn]

theorem oneAdd_constantCoeff (c : R0) :
    PowerSeries.constantCoeff (oneAdd c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [oneAdd]

theorem oneAdd_def (c : R0) :
    oneAdd c = 1 + PowerSeries.C c * PowerSeries.X := by
  unfold oneAdd
  rfl

theorem oneAdd_coeff (c : R0) (n : ℕ) :
    PowerSeries.coeff n (oneAdd c) =
      if n = 0 then 1 else if n = 1 then c else 0 := by
  rw [oneAdd_def, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X]
  split_ifs <;> simp_all

theorem exp_subst_logOneAdd (c : R0) :
    (PowerSeries.exp R0).subst (logOneAdd c) = oneAdd c := by
  have hres : PowerSeries.rescale c (1 + PowerSeries.X : PowerSeries R0) = oneAdd c := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_rescale]
    cases n with
    | zero => simp [oneAdd]
    | succ n =>
        cases n with
        | zero => simp [oneAdd]
        | succ n =>
            simp [oneAdd, PowerSeries.coeff_X]
  have hf : PowerSeries.constantCoeff
      (PowerSeries.rescale c (1 + PowerSeries.X : PowerSeries R0)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
    norm_num
  have hlog : PowerSeries.logOf
      (PowerSeries.rescale c (1 + PowerSeries.X : PowerSeries R0)) = logOneAdd c := by
    rw [PowerSeries.logOf_rescale c (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp)]
    rw [PowerSeries.logOf_one_add_X]
    rfl
  rw [← hlog, ← hres]
  exact PowerSeries.subst_exp_logOf hf

theorem shiftSubst_coeff (n : ℕ) :
    PowerSeries.coeff n shiftSubst =
      if n = 0 then 0
      else (-1 : R0) ^ (n - 1) * LaurentPolynomial.T ((n - 1 : ℕ) : ℤ) := by
  rw [shiftSubst, PowerSeries.coeff_mk]

theorem shiftSubst_constantCoeff :
    PowerSeries.constantCoeff (shiftSubst (H := H)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, shiftSubst_coeff]
  simp

theorem shiftSubst_mul_oneAdd :
    shiftSubst * oneAdd zR = PowerSeries.X := by
  have hprod : shiftSubst * oneAdd zR =
      shiftSubst + PowerSeries.C zR * (shiftSubst * PowerSeries.X) := by
    rw [oneAdd, mul_add, mul_one]
    rw [show shiftSubst * (PowerSeries.C zR * PowerSeries.X) =
        PowerSeries.C zR * (shiftSubst * PowerSeries.X) by ring]
  apply PowerSeries.ext
  intro n
  rw [hprod, map_add, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
      rw [shiftSubst_coeff]
      have h0 : PowerSeries.coeff 0 (shiftSubst (H := H) * PowerSeries.X) = 0 := by
        rw [PowerSeries.coeff_mul]
        simp [PowerSeries.coeff_X]
      rw [h0, mul_zero, add_zero]
      simp [PowerSeries.coeff_X]
  | succ n =>
      rw [PowerSeries.coeff_succ_mul_X, shiftSubst_coeff, shiftSubst_coeff]
      cases n with
      | zero =>
          simp [PowerSeries.coeff_X]
      | succ m =>
          simp only [Nat.succ_ne_zero, if_false, Nat.succ_eq_add_one, Nat.add_sub_cancel]
          have hT : (LaurentPolynomial.T ((m : ℕ) : ℤ) : R0) * zR =
              (LaurentPolynomial.T ((m + 1 : ℕ) : ℤ) : R0) := by
            rw [show zR = (LaurentPolynomial.T (1 : ℤ) : R0) from rfl,
              ← LaurentPolynomial.T_add]
            rw [show ((m : ℤ) + (1 : ℤ)) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl]
          have hpow : (-1 : R0) ^ (m + 1) = - (-1 : R0) ^ m := by
            rw [pow_succ]
            ring
          have hR : PowerSeries.coeff (m + 1 + 1) (PowerSeries.X : PowerSeries R0) = 0 := by
            rw [PowerSeries.coeff_X, if_neg (by omega)]
          rw [hR]
          rw [show zR * ((-1 : R0) ^ m * LaurentPolynomial.T ((m : ℕ) : ℤ)) =
              (-1 : R0) ^ m * ((LaurentPolynomial.T ((m : ℕ) : ℤ) : R0) * zR) by ring]
          rw [hT, hpow]
          ring

theorem fallingCoeff_self_succ (e : R0) (m : ℕ) :
    fallingCoeff e (((m + 1 : ℕ) : ℤ)) (m + 1) =
      (e - (m : R0) * LaurentPolynomial.T (1 : ℤ)) *
        fallingCoeff e ((m : ℕ) : ℤ) m := by
  have h := fallingCoeff_succ_left e ((m + 1 : ℕ) : ℤ) m
  simpa using h

theorem powFactor_coeff (e : R0) (m : ℕ) :
    PowerSeries.coeff m (powFactor e) =
      ratInvFact (H := H) m * fallingCoeff e m m := by
  rw [powFactor, PowerSeries.coeff_mk]

theorem powFactor_constantCoeff (e : R0) :
    PowerSeries.constantCoeff (powFactor e) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powFactor_coeff]
  simp

end HodgeAtoms
