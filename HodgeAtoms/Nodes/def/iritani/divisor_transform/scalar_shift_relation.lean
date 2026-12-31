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
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_shift_sub_shift

public noncomputable section

open scoped Classical BigOperators
open HahnSeries
namespace HodgeAtoms

variable {H : Type*} [CommRing H] [Algebra ℚ H]

local notation "R0" => LaurentPolynomial H
local notation "LSer" => LaurentSeries (LaurentPolynomial H)
local notation "zR" => (LaurentPolynomial.T (1 : ℤ) : R0)

/-- Substitution into the exponential at zero gives one. -/
theorem exp_subst_zero :
    (PowerSeries.exp R0).subst (0 : PowerSeries R0) = 1 := by
  rw [PowerSeries.subst_zero_eq_C_constantCoeff]
  simp

/-- `exp(C(j) log(1+zX)) = (1+zX)^j`. -/
theorem exp_subst_C_nat_mul (j : ℕ) :
    (PowerSeries.exp R0).subst
        (PowerSeries.C ((j : ℕ) : R0) * logOneAdd zR) = (oneAdd zR) ^ j := by
  induction j with
  | zero =>
      rw [Nat.cast_zero, map_zero, zero_mul, exp_subst_zero]
      rfl
  | succ j ih =>
      have hsplit : PowerSeries.C (((j + 1 : ℕ) : R0)) * logOneAdd zR =
          PowerSeries.C ((j : ℕ) : R0) * logOneAdd zR + logOneAdd zR := by
        rw [show (((j + 1 : ℕ) : R0)) = ((j : ℕ) : R0) + 1 by push_cast; ring]
        rw [map_add, add_mul]
        simp
      have h2 : PowerSeries.HasSubst (logOneAdd zR) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (logOneAdd_constantCoeff zR)
      have h1 : PowerSeries.HasSubst
          (PowerSeries.C ((j : ℕ) : R0) * logOneAdd zR) :=
        PowerSeries.HasSubst.mul_right (g := PowerSeries.C ((j : ℕ) : R0)) h2
      rw [hsplit, PowerSeries.subst_exp_add h1 h2, ih,
        show (PowerSeries.exp R0).subst (logOneAdd zR) = oneAdd zR from
          exp_subst_logOneAdd zR, ← pow_succ]

/-- `powFactor e * shiftSubst^j = X^j * powFactor (e - j z)`. -/
theorem powFactor_mul_shiftSubst_pow (e : R0) (j : ℕ) :
    powFactor e * ((shiftSubst (H := H)) ^ j) =
      PowerSeries.X ^ j * powFactor (e - ((j : ℕ) : R0) * zR) := by
  have harg : (e - ((j : ℕ) : R0) * zR) *
        LaurentPolynomial.T (-1 : ℤ) + ((j : ℕ) : R0) =
      e * LaurentPolynomial.T (-1 : ℤ) := by
    have hz : zR * LaurentPolynomial.T (-1 : ℤ) = 1 := laurentT_one_mul_neg_one
    calc
      (e - ((j : ℕ) : R0) * zR) * LaurentPolynomial.T (-1 : ℤ) + ((j : ℕ) : R0)
        = e * LaurentPolynomial.T (-1 : ℤ) -
            ((j : ℕ) : R0) * (zR * LaurentPolynomial.T (-1 : ℤ)) +
            ((j : ℕ) : R0) := by ring
      _ = e * LaurentPolynomial.T (-1 : ℤ) := by rw [hz]; ring
  have hg : PowerSeries.C (e * LaurentPolynomial.T (-1 : ℤ)) * logOneAdd zR =
      PowerSeries.C ((e - ((j : ℕ) : R0) * zR) *
          LaurentPolynomial.T (-1 : ℤ)) * logOneAdd zR +
        PowerSeries.C ((j : ℕ) : R0) * logOneAdd zR := by
    rw [← add_mul, ← map_add, harg]
  have h2 : PowerSeries.HasSubst
      (PowerSeries.C ((j : ℕ) : R0) * logOneAdd zR) :=
    PowerSeries.HasSubst.mul_right (g := PowerSeries.C ((j : ℕ) : R0))
      (PowerSeries.HasSubst.of_constantCoeff_zero' (logOneAdd_constantCoeff zR))
  have h1 : PowerSeries.HasSubst
      (PowerSeries.C ((e - ((j : ℕ) : R0) * zR) *
          LaurentPolynomial.T (-1 : ℤ)) * logOneAdd zR) :=
    PowerSeries.HasSubst.mul_right
      (g := PowerSeries.C ((e - ((j : ℕ) : R0) * zR) *
        LaurentPolynomial.T (-1 : ℤ)))
      (PowerSeries.HasSubst.of_constantCoeff_zero' (logOneAdd_constantCoeff zR))
  have hpowFactor_sum : powFactor e =
      powFactor (e - ((j : ℕ) : R0) * zR) * (oneAdd zR) ^ j := by
    calc
      powFactor e = (PowerSeries.exp R0).subst
          (PowerSeries.C (e * LaurentPolynomial.T (-1 : ℤ)) * logOneAdd zR) :=
        powFactor_eq_exp e
      _ = (PowerSeries.exp R0).subst
          (PowerSeries.C ((e - ((j : ℕ) : R0) * zR) *
              LaurentPolynomial.T (-1 : ℤ)) * logOneAdd zR +
            PowerSeries.C ((j : ℕ) : R0) * logOneAdd zR) := by rw [hg]
      _ = (PowerSeries.exp R0).subst
            (PowerSeries.C ((e - ((j : ℕ) : R0) * zR) *
              LaurentPolynomial.T (-1 : ℤ)) * logOneAdd zR) *
          (PowerSeries.exp R0).subst
            (PowerSeries.C ((j : ℕ) : R0) * logOneAdd zR) :=
        PowerSeries.subst_exp_add h1 h2
      _ = powFactor (e - ((j : ℕ) : R0) * zR) * (oneAdd zR) ^ j := by
        rw [← powFactor_eq_exp (e - ((j : ℕ) : R0) * zR), exp_subst_C_nat_mul j]
  have hone : (oneAdd zR) ^ j * (shiftSubst (H := H)) ^ j = PowerSeries.X ^ j := by
    rw [← mul_pow, mul_comm (oneAdd zR) (shiftSubst (H := H)), shiftSubst_mul_oneAdd]
  calc
    powFactor e * (shiftSubst (H := H)) ^ j
      = (powFactor (e - ((j : ℕ) : R0) * zR) * (oneAdd zR) ^ j) *
          (shiftSubst (H := H)) ^ j := by rw [hpowFactor_sum]
    _ = powFactor (e - ((j : ℕ) : R0) * zR) *
          ((oneAdd zR) ^ j * (shiftSubst (H := H)) ^ j) := by ring
    _ = powFactor (e - ((j : ℕ) : R0) * zR) * PowerSeries.X ^ j := by rw [hone]
    _ = PowerSeries.X ^ j * powFactor (e - ((j : ℕ) : R0) * zR) := by ring

theorem scalarU_subst_relation (e : R0) :
    (scalarU e).subst (shiftSubst (H := H)) * powFactor e *
      (1 - PowerSeries.C e * (shiftSubst (H := H))) = scalarU e := by
  classical
  let h : PowerSeries R0 := scalarRatioExponent e
  let a : R0 := e * LaurentPolynomial.T (-1 : ℤ)
  let L : PowerSeries R0 := logOneAdd zR
  let M : PowerSeries R0 := logOneAdd (zR - e)
  have hh0 : PowerSeries.constantCoeff h = 0 := by
    dsimp [h]
    exact scalarRatioExponent_constantCoeff e
  have hL_const : PowerSeries.constantCoeff L = 0 := by
    dsimp [L]
    exact logOneAdd_constantCoeff zR
  have hM_const : PowerSeries.constantCoeff M = 0 := by
    dsimp [M]
    exact logOneAdd_constantCoeff (zR - e)
  have hU_exp : scalarU e = (PowerSeries.exp R0).subst (-h) := by
    rw [scalarU_eq_exp e]
    dsimp [h]
    rw [scalarRatioExponent_eq e]
    congr 1
    abel
  have hneg_has : PowerSeries.HasSubst (-h : PowerSeries R0) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    rw [map_neg, hh0, neg_zero]
  have hb : PowerSeries.HasSubst (shiftSubst (H := H)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (shiftSubst_constantCoeff (H := H))
  have hnegsub : PowerSeries.subst (shiftSubst (H := H)) (-h) =
      - PowerSeries.subst (shiftSubst (H := H)) h := by
    have hmap := map_neg
      (PowerSeries.substAlgHom (R := R0) (S := R0) hb) h
    simpa only [PowerSeries.coe_substAlgHom] using hmap
  have hshiftU : (scalarU e).subst (shiftSubst (H := H)) =
      (PowerSeries.exp R0).subst
        (-(PowerSeries.subst (shiftSubst (H := H)) h)) := by
    rw [hU_exp]
    rw [PowerSeries.subst_comp_subst_apply hneg_has hb (PowerSeries.exp R0)]
    rw [hnegsub]
  have hpowF : powFactor e =
      (PowerSeries.exp R0).subst (PowerSeries.C a * L) := by
    dsimp [a, L]
    exact powFactor_eq_exp e
  have hB_mul : (1 - PowerSeries.C e * (shiftSubst (H := H))) * oneAdd zR =
      oneAdd (zR - e) := by
    rw [oneAdd_def, oneAdd_def]
    rw [show (1 - PowerSeries.C e * (shiftSubst (H := H))) *
          (1 + PowerSeries.C zR * PowerSeries.X) =
        (1 + PowerSeries.C zR * PowerSeries.X) -
          PowerSeries.C e *
            ((shiftSubst (H := H)) * (1 + PowerSeries.C zR * PowerSeries.X)) by ring]
    have hsg : (shiftSubst (H := H)) *
        (1 + PowerSeries.C zR * PowerSeries.X) = PowerSeries.X := by
      simpa [oneAdd_def] using shiftSubst_mul_oneAdd (H := H)
    rw [hsg]
    rw [show PowerSeries.C (zR - e) = PowerSeries.C zR - PowerSeries.C e by simp]
    ring
  have hL_has : PowerSeries.HasSubst L :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hL_const
  have hM_has : PowerSeries.HasSubst M :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hM_const
  have hnegL_has : PowerSeries.HasSubst (-L : PowerSeries R0) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    rw [map_neg, hL_const, neg_zero]
  have hB_eq : 1 - PowerSeries.C e * (shiftSubst (H := H)) =
      (PowerSeries.exp R0).subst (M + -L) := by
    have hLlog : (PowerSeries.exp R0).subst L = oneAdd zR := by
      dsimp [L]
      exact exp_subst_logOneAdd zR
    have hMlog : (PowerSeries.exp R0).subst M = oneAdd (zR - e) := by
      dsimp [M]
      exact exp_subst_logOneAdd (zR - e)
    have hmul : (1 - PowerSeries.C e * (shiftSubst (H := H))) *
        (PowerSeries.exp R0).subst L = (PowerSeries.exp R0).subst M := by
      rw [hLlog, hMlog]
      exact hB_mul
    have hinv : (PowerSeries.exp R0).subst L *
        (PowerSeries.exp R0).subst (-L) = 1 := by
      rw [← PowerSeries.subst_exp_add hL_has hnegL_has]
      have hzero : L + -L = (0 : PowerSeries R0) := by abel
      rw [hzero, exp_subst_zero]
    calc
      1 - PowerSeries.C e * shiftSubst
        = (1 - PowerSeries.C e * shiftSubst) * 1 := by rw [mul_one]
      _ = (1 - PowerSeries.C e * shiftSubst) *
            ((PowerSeries.exp R0).subst L *
              (PowerSeries.exp R0).subst (-L)) := by rw [hinv]
      _ = ((1 - PowerSeries.C e * shiftSubst) *
            (PowerSeries.exp R0).subst L) *
              (PowerSeries.exp R0).subst (-L) := by ring
      _ = (PowerSeries.exp R0).subst M *
            (PowerSeries.exp R0).subst (-L) := by rw [hmul]
      _ = (PowerSeries.exp R0).subst (M + -L) :=
        (PowerSeries.subst_exp_add hM_has hnegL_has).symm
  have hshift_eq : h - PowerSeries.subst (shiftSubst (H := H)) h =
      PowerSeries.C (1 - a) * L - M := by
    dsimp [h, a, L, M]
    exact scalarRatioExponent_sub_shift e
  have hsub_eq : PowerSeries.subst (shiftSubst (H := H)) h =
      h - PowerSeries.C (1 - a) * L + M := by
    calc
      PowerSeries.subst (shiftSubst (H := H)) h
        = h - (h - PowerSeries.subst (shiftSubst (H := H)) h) := by abel
      _ = h - (PowerSeries.C (1 - a) * L - M) := by rw [hshift_eq]
      _ = h - PowerSeries.C (1 - a) * L + M := by abel
  have hCsum : PowerSeries.C (1 - a) * L + PowerSeries.C a * L = L := by
    rw [← add_mul, ← map_add, sub_add_cancel, map_one, one_mul]
  have harg_eq : -(PowerSeries.subst (shiftSubst (H := H)) h) +
        PowerSeries.C a * L + M + -L = -h := by
    rw [hsub_eq]
    calc
      -(h - PowerSeries.C (1 - a) * L + M) +
            PowerSeries.C a * L + M + -L
        = -h + (PowerSeries.C (1 - a) * L + PowerSeries.C a * L) +
            (M - M) - L := by abel
      _ = -h := by rw [hCsum]; abel
  have hsub_const : PowerSeries.constantCoeff
      (PowerSeries.subst (shiftSubst (H := H)) h) = 0 := by
    have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero'
      (shiftSubst_constantCoeff (H := H)) (f := h)
    simpa [hh0] using h
  have hneg_sub_has : PowerSeries.HasSubst
      (-(PowerSeries.subst (shiftSubst (H := H)) h)) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    rw [map_neg, hsub_const, neg_zero]
  have hCaL_has : PowerSeries.HasSubst (PowerSeries.C a * L) :=
    PowerSeries.HasSubst.mul_right (g := PowerSeries.C a) hL_has
  have hcomb_has : PowerSeries.HasSubst
      (-(PowerSeries.subst (shiftSubst (H := H)) h) +
        PowerSeries.C a * L) := PowerSeries.HasSubst.add hneg_sub_has hCaL_has
  have hML_has : PowerSeries.HasSubst (M + -L) := PowerSeries.HasSubst.add hM_has hnegL_has
  calc
    (scalarU e).subst (shiftSubst (H := H)) * powFactor e *
        (1 - PowerSeries.C e * (shiftSubst (H := H)))
      = (PowerSeries.exp R0).subst
            (-(PowerSeries.subst (shiftSubst (H := H)) h)) *
          (PowerSeries.exp R0).subst (PowerSeries.C a * L) *
          (PowerSeries.exp R0).subst (M + -L) := by rw [hshiftU, hpowF, hB_eq]
    _ = (PowerSeries.exp R0).subst
          (-(PowerSeries.subst (shiftSubst (H := H)) h) +
            PowerSeries.C a * L) *
          (PowerSeries.exp R0).subst (M + -L) := by
        rw [← PowerSeries.subst_exp_add hneg_sub_has hCaL_has]
    _ = (PowerSeries.exp R0).subst
          (-(PowerSeries.subst (shiftSubst (H := H)) h) +
            PowerSeries.C a * L + (M + -L)) := by
        rw [← PowerSeries.subst_exp_add hcomb_has hML_has]
    _ = (PowerSeries.exp R0).subst (-h) := by
        congr 1
        simpa [add_assoc] using harg_eq
    _ = scalarU e := hU_exp.symm


end HodgeAtoms
