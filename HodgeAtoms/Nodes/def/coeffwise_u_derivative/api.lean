module

public import HodgeAtoms.Nodes.«def».coeffwise_u_derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
import all HodgeAtoms.Nodes.«def».coeffwise_u_derivative
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Derivation

public section

open PowerSeries

variable {R : Type*} [CommRing R]

theorem coeffwiseUDerivative_coeff (G : PowerSeries (Polynomial R)) (k : ℕ) :
    coeff k (coeffwiseUDerivative G) = Polynomial.derivative (coeff k G) := by
  unfold coeffwiseUDerivative
  rw [coeff_mk]

theorem coeffwiseUDerivative_add (F G : PowerSeries (Polynomial R)) :
    coeffwiseUDerivative (F + G) = coeffwiseUDerivative F + coeffwiseUDerivative G := by
  ext k
  simp [coeffwiseUDerivative_coeff]

theorem coeffwiseUDerivative_sub (F G : PowerSeries (Polynomial R)) :
    coeffwiseUDerivative (F - G) = coeffwiseUDerivative F - coeffwiseUDerivative G := by
  ext k
  simp [coeffwiseUDerivative_coeff]

theorem coeffwiseUDerivative_mul (F G : PowerSeries (Polynomial R)) :
    coeffwiseUDerivative (F * G) =
      coeffwiseUDerivative F * G + F * coeffwiseUDerivative G := by
  ext k
  simp only [coeffwiseUDerivative_coeff, coeff_mul, map_add, map_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

theorem coeffwiseUDerivative_C (p : Polynomial R) :
    coeffwiseUDerivative (C p) = C (Polynomial.derivative p) := by
  ext k
  rcases k with _ | k <;> simp [coeffwiseUDerivative_coeff, coeff_C]

theorem coeffwiseUDerivative_X_pow (n : ℕ) :
    coeffwiseUDerivative (X ^ n : PowerSeries (Polynomial R)) = 0 := by
  ext k
  simp only [coeffwiseUDerivative_coeff, coeff_X_pow, map_zero]
  split_ifs <;> simp

theorem coeffwiseUDerivative_X :
    coeffwiseUDerivative (X : PowerSeries (Polynomial R)) = 0 := by
  simpa using coeffwiseUDerivative_X_pow (R := R) 1

theorem coeffwiseUDerivative_rescale_exp [Algebra ℚ R] (b : R) :
    coeffwiseUDerivative (rescale (Polynomial.C b * Polynomial.X) (exp (Polynomial R))) =
      C (Polynomial.C b) * X * rescale (Polynomial.C b * Polynomial.X) (exp (Polynomial R)) := by
  refine PowerSeries.ext fun k => ?_
  rw [coeffwiseUDerivative_coeff, coeff_rescale, mul_assoc, mul_comm X, ← mul_assoc]
  rcases k with _ | k
  · simp
  · rw [coeff_succ_mul_X, coeff_C_mul, coeff_rescale, coeff_exp, coeff_exp, mul_pow, mul_pow]
    have key : ((k + 1 : ℕ) : R) * algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) =
        algebraMap ℚ R (1 / (k.factorial : ℚ)) := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    simp only [Polynomial.algebraMap_apply, ← Polynomial.C_pow, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X_pow, zero_mul, zero_add, mul_zero,
      add_zero, Nat.add_sub_cancel]
    rw [← key, Polynomial.C_mul, pow_succ]
    simp only [map_mul, map_pow]
    ring

/-- A derivation on power series in `t` with polynomial coefficients whose `t^k`-coefficient only
depends on the coefficients up to `t^(k+1)` satisfies the chain rule for substitution of a power
series with coefficients in `R`. -/
private theorem chain_rule_of_local
    (D : Derivation R (PowerSeries (Polynomial R)) (PowerSeries (Polynomial R)))
    (hD : ∀ (G H : PowerSeries (Polynomial R)) (k : ℕ),
      (∀ j ≤ k + 1, coeff j G = coeff j H) → coeff k (D G) = coeff k (D H))
    (F : PowerSeries R) (a : PowerSeries (Polynomial R)) (ha : HasSubst a) :
    D (subst a F) = subst a (derivative (R := R) F) * D a := by
  refine PowerSeries.ext fun k => ?_
  obtain ⟨m, hm⟩ := (ha.eventually_coeff_pow_eq_zero (k + 1)).exists_forall_of_atTop
  have h1 : ∀ j ≤ k + 1, coeff j (subst a F) =
      coeff j (subst a ((trunc (m + 1) F : Polynomial R) : PowerSeries R)) := by
    intro j hj
    rw [coeff_subst' ha, coeff_subst' ha]
    refine finsum_congr fun d => ?_
    obtain hd | hd := lt_or_ge d m
    · rw [coeff_coe_trunc_of_lt (by omega)]
    · simp [hm d hd j hj]
  rw [hD _ _ k h1, subst_coe ha, Derivation.comp_aeval_eq, smul_eq_mul, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
  have hij' := Finset.mem_antidiagonal.mp hij
  congr 1
  rw [← subst_coe ha, coeff_subst' ha, coeff_subst' ha]
  refine finsum_congr fun d => ?_
  obtain hd | hd := lt_or_ge d m
  · congr 1
    rw [Polynomial.coeff_coe, Polynomial.coeff_derivative, coeff_trunc, if_pos (by omega),
      coeff_derivative]
  · simp [hm d hd i (by simp at hij'; omega)]

/-- The `u`-derivative packaged as an `R`-derivation. -/
private noncomputable def uDerivation :
    Derivation R (PowerSeries (Polynomial R)) (PowerSeries (Polynomial R)) :=
  Derivation.mk'
    { toFun := coeffwiseUDerivative
      map_add' := coeffwiseUDerivative_add
      map_smul' := fun r G => by
        refine PowerSeries.ext fun k => ?_
        simp [coeffwiseUDerivative_coeff] }
    (fun F G => by
      show coeffwiseUDerivative (F * G) = F • coeffwiseUDerivative G + G • coeffwiseUDerivative F
      rw [coeffwiseUDerivative_mul, smul_eq_mul, smul_eq_mul]
      ring)

/-- Chain rule for the `u`-derivative of a substitution of a constant power series. -/
theorem coeffwiseUDerivative_subst [Algebra ℚ R] (F : PowerSeries R) (a : PowerSeries (Polynomial R))
    (ha : constantCoeff a = 0) :
    coeffwiseUDerivative (subst a F) = coeffwiseUDerivative a * subst a (derivative (R := R) F) := by
  have h := chain_rule_of_local (uDerivation (R := R)) (fun G H k hGH => by
    show coeff k (coeffwiseUDerivative G) = coeff k (coeffwiseUDerivative H)
    rw [coeffwiseUDerivative_coeff, coeffwiseUDerivative_coeff, hGH k (by omega)])
    F a (HasSubst.of_constantCoeff_zero ha)
  rw [mul_comm]
  exact h

/-- Chain rule for the `u`-derivative of the exponential of a power series. -/
theorem coeffwiseUDerivative_subst_exp [Algebra ℚ R] (a : PowerSeries (Polynomial R))
    (ha : constantCoeff a = 0) :
    coeffwiseUDerivative (subst a (exp (Polynomial R))) =
      coeffwiseUDerivative a * subst a (exp (Polynomial R)) := by
  have hs : subst a (exp (Polynomial R)) = subst a (exp R) := by
    refine PowerSeries.ext fun e => ?_
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero ha),
      coeff_subst' (HasSubst.of_constantCoeff_zero ha)]
    refine finsum_congr fun d => ?_
    rw [coeff_exp, coeff_exp, algebraMap_smul, algebraMap_smul]
  rw [hs, coeffwiseUDerivative_subst _ _ ha, derivative_exp]

/-- Chain rule for the `t`-derivative of a substitution of a power series with coefficients in
`R` into a power series with polynomial coefficients. -/
theorem coeffwiseUDerivative_derivative_subst [Algebra ℚ R] (F : PowerSeries R)
    (a : PowerSeries (Polynomial R)) (ha : constantCoeff a = 0) :
    derivative (R := Polynomial R) (subst a F) =
      derivative (R := Polynomial R) a * subst a (derivative (R := R) F) := by
  have hs : ∀ G : PowerSeries R,
      subst a (map (algebraMap R (Polynomial R)) G) = subst a G := by
    intro G
    refine PowerSeries.ext fun e => ?_
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero ha),
      coeff_subst' (HasSubst.of_constantCoeff_zero ha)]
    refine finsum_congr fun d => ?_
    rw [coeff_map, algebraMap_smul]
  have hd : PowerSeries.derivative (R := Polynomial R) (map (algebraMap R (Polynomial R)) F) =
      map (algebraMap R (Polynomial R)) (PowerSeries.derivative (R := R) F) := by
    refine PowerSeries.ext fun k => ?_
    simp [coeff_derivative, coeff_map]
  rw [← hs F, PowerSeries.derivative_subst (HasSubst.of_constantCoeff_zero ha), hd, hs, mul_comm]

theorem coeffwiseUDerivative_derivative_rescale_exp [Algebra ℚ R] (p : Polynomial R) :
    derivative (R := Polynomial R) (rescale p (exp (Polynomial R))) =
      C p * rescale p (exp (Polynomial R)) := by
  refine PowerSeries.ext fun k => ?_
  rw [coeff_derivative, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp]
  have key : algebraMap ℚ (Polynomial R) (1 / ((k + 1).factorial : ℚ)) * ((k : Polynomial R) + 1) =
      algebraMap ℚ (Polynomial R) (1 / (k.factorial : ℚ)) := by
    rw [show ((k : Polynomial R) + 1) = algebraMap ℚ (Polynomial R) ((k : ℚ) + 1) by simp,
      ← map_mul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [pow_succ, mul_assoc, mul_assoc, key]
  ring
