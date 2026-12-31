module

public import HodgeAtoms.Nodes.«def».coeffwise_inner_derivative
public import HodgeAtoms.Nodes.«def».coeffwise_u_derivative.api
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
import all HodgeAtoms.Nodes.«def».coeffwise_inner_derivative
import Mathlib.Tactic.Ring

public section

open PowerSeries

variable {R : Type*} [CommRing R]

theorem coeffwiseInnerDerivative_coeff (G : PowerSeries (Polynomial (Polynomial R)))
    (k : ℕ) :
    coeff k (coeffwiseInnerDerivative G) =
      innerCoefficientDerivative (coeff k G) := by
  unfold coeffwiseInnerDerivative
  rw [coeff_mk]

theorem coeffwiseInnerDerivative_coeff_coeff
    (G : PowerSeries (Polynomial (Polynomial R))) (k i : ℕ) :
    (coeff k (coeffwiseInnerDerivative G)).coeff i =
      Polynomial.derivative ((coeff k G).coeff i) := by
  rw [coeffwiseInnerDerivative_coeff, innerCoefficientDerivative_coeff]

theorem innerCoefficientDerivative_add (P Q : Polynomial (Polynomial R)) :
    innerCoefficientDerivative (P + Q) =
      innerCoefficientDerivative P + innerCoefficientDerivative Q := by
  ext i
  simp [innerCoefficientDerivative_coeff]

theorem innerCoefficientDerivative_mul (P Q : Polynomial (Polynomial R)) :
    innerCoefficientDerivative (P * Q) =
      innerCoefficientDerivative P * Q + P * innerCoefficientDerivative Q := by
  ext i
  simp only [innerCoefficientDerivative_coeff, Polynomial.coeff_add, Polynomial.coeff_mul,
    map_sum, Polynomial.derivative_mul, Finset.sum_add_distrib]

theorem coeffwiseInnerDerivative_add (F G : PowerSeries (Polynomial (Polynomial R))) :
    coeffwiseInnerDerivative (F + G) =
      coeffwiseInnerDerivative F + coeffwiseInnerDerivative G := by
  ext k
  simp [coeffwiseInnerDerivative_coeff, innerCoefficientDerivative_add]

theorem coeffwiseInnerDerivative_sub (F G : PowerSeries (Polynomial (Polynomial R))) :
    coeffwiseInnerDerivative (F - G) =
      coeffwiseInnerDerivative F - coeffwiseInnerDerivative G := by
  refine PowerSeries.ext fun k => Polynomial.ext fun i => ?_
  simp [coeffwiseInnerDerivative_coeff_coeff]

theorem coeffwiseInnerDerivative_mul (F G : PowerSeries (Polynomial (Polynomial R))) :
    coeffwiseInnerDerivative (F * G) =
      coeffwiseInnerDerivative F * G + F * coeffwiseInnerDerivative G := by
  refine PowerSeries.ext fun k => Polynomial.ext fun i => ?_
  simp [coeffwiseInnerDerivative_coeff_coeff, coeff_mul, Polynomial.coeff_mul,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

theorem coeffwiseInnerDerivative_C (p : Polynomial (Polynomial R)) :
    coeffwiseInnerDerivative (C p) = C (innerCoefficientDerivative p) := by
  have hz : innerCoefficientDerivative (0 : Polynomial (Polynomial R)) = 0 := by
    ext i
    simp [innerCoefficientDerivative_coeff]
  refine PowerSeries.ext fun k => ?_
  by_cases hk : k = 0
  · subst hk
    simp [coeffwiseInnerDerivative_coeff, coeff_C]
  · simp [coeffwiseInnerDerivative_coeff, coeff_C, hk, hz]

theorem coeffwiseInnerDerivative_X_pow (n : ℕ) :
    coeffwiseInnerDerivative (X ^ n : PowerSeries (Polynomial (Polynomial R))) = 0 := by
  refine PowerSeries.ext fun k => Polynomial.ext fun i => ?_
  simp only [coeffwiseInnerDerivative_coeff_coeff, coeff_X_pow]
  split_ifs with hk
  · rcases i with _ | i <;> simp [Polynomial.coeff_one]
  · simp

theorem coeffwiseInnerDerivative_rescale_exp [Algebra ℚ R] (p : Polynomial (Polynomial R)) :
    coeffwiseInnerDerivative (rescale p (exp (Polynomial (Polynomial R)))) =
      X * (C (innerCoefficientDerivative p) *
        rescale p (exp (Polynomial (Polynomial R)))) := by
  have hinner1 : innerCoefficientDerivative (1 : Polynomial (Polynomial R)) = 0 := by
    refine Polynomial.ext fun i => ?_
    simp only [innerCoefficientDerivative_coeff, Polynomial.coeff_one, Polynomial.coeff_zero]
    split_ifs <;> first | exact Polynomial.derivative_zero | exact Polynomial.derivative_C | simp [-Stacks.Polynomial.Bivariate.coeff_derivX]
  have hpow : ∀ n : ℕ, innerCoefficientDerivative (p ^ n) =
      (n : Polynomial (Polynomial R)) * p ^ (n - 1) * innerCoefficientDerivative p := by
    intro n
    induction n with
    | zero => simp [hinner1]
    | succ n ih =>
      rcases n with _ | n
      · simp
      · rw [pow_succ, innerCoefficientDerivative_mul, ih]
        push_cast
        ring
  have hconst : ∀ q : ℚ,
      innerCoefficientDerivative (algebraMap ℚ (Polynomial (Polynomial R)) q) = 0 := by
    intro q
    refine Polynomial.ext fun i => ?_
    simp only [innerCoefficientDerivative_coeff, Polynomial.algebraMap_apply,
      Polynomial.coeff_C, Polynomial.coeff_zero]
    split_ifs <;> first | exact Polynomial.derivative_zero | exact Polynomial.derivative_C | simp [-Stacks.Polynomial.Bivariate.coeff_derivX]
  refine PowerSeries.ext fun k => ?_
  rw [coeffwiseInnerDerivative_coeff, coeff_rescale, coeff_exp]
  rcases k with _ | k
  · simp [hinner1]
  · rw [coeff_succ_X_mul, coeff_C_mul, coeff_rescale, coeff_exp,
      innerCoefficientDerivative_mul, hpow (k + 1), hconst, mul_zero, add_zero]
    have key : ((k + 1 : ℕ) : Polynomial (Polynomial R)) *
        algebraMap ℚ (Polynomial (Polynomial R)) (1 / (((k + 1).factorial : ℕ) : ℚ)) =
        algebraMap ℚ (Polynomial (Polynomial R)) (1 / ((k.factorial : ℕ) : ℚ)) := by
      rw [show ((k + 1 : ℕ) : Polynomial (Polynomial R)) =
          algebraMap ℚ (Polynomial (Polynomial R)) ((k : ℚ) + 1) by simp, ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    rw [Nat.add_sub_cancel]
    linear_combination (p ^ k * innerCoefficientDerivative p) * key

/-- Two-term chain rule for a coefficientwise derivation on power series: if `DA` and `DB`
are coefficientwise derivations on `PowerSeries A` and `PowerSeries B` agreeing on
coefficients through `DA0`, then `DB (subst a F) = subst a (DA F) + subst a (F') * DB a`. -/
theorem coeffwiseDeriv_subst_aux {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (DA : PowerSeries A → PowerSeries A) (DB : PowerSeries B → PowerSeries B)
    (DA0 : A → A) (DB0 : B → B)
    (hA_add : ∀ F G : PowerSeries A, DA (F + G) = DA F + DA G)
    (hA_mul : ∀ F G : PowerSeries A, DA (F * G) = DA F * G + F * DA G)
    (hA_coeff : ∀ (F : PowerSeries A) (j : ℕ), coeff j (DA F) = DA0 (coeff j F))
    (hA_C : ∀ c : A, DA (C c) = C (DA0 c))
    (hA_X_pow : ∀ d : ℕ, DA ((X : PowerSeries A) ^ d) = 0)
    (hB_add : ∀ F G : PowerSeries B, DB (F + G) = DB F + DB G)
    (hB_mul : ∀ F G : PowerSeries B, DB (F * G) = DB F * G + F * DB G)
    (hB_coeff : ∀ (F : PowerSeries B) (j : ℕ), coeff j (DB F) = DB0 (coeff j F))
    (hB_C : ∀ c : A, DB (algebraMap A (PowerSeries B) c) =
      algebraMap A (PowerSeries B) (DA0 c))
    (F : PowerSeries A) (a : PowerSeries B) (ha : HasSubst a) :
    DB (subst a F) = subst a (DA F) + subst a (derivative F) * DB a := by
  have hsubst_zero : subst a (0 : PowerSeries A) = 0 := by
    rw [← coe_substAlgHom ha, map_zero]
  have hsubst_add : ∀ F G : PowerSeries A, subst a (F + G) = subst a F + subst a G := by
    intro F G
    rw [← coe_substAlgHom ha, map_add, coe_substAlgHom]
  have hsubst_mul : ∀ F G : PowerSeries A, subst a (F * G) = subst a F * subst a G := by
    intro F G
    rw [← coe_substAlgHom ha, map_mul, coe_substAlgHom]
  have hsubst_pow : ∀ (F : PowerSeries A) (n : ℕ), subst a (F ^ n) = (subst a F) ^ n := by
    intro F n
    rw [← coe_substAlgHom ha, map_pow, coe_substAlgHom]
  have hsubst_C : ∀ c : A, subst a (C c) = algebraMap A (PowerSeries B) c := by
    intro c
    rw [← coe_substAlgHom ha,
      show (C c : PowerSeries A) = algebraMap A (PowerSeries A) c by
        rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]]
    exact AlgHom.commutes _ _
  have hDB1 : DB 1 = 0 := by
    have h := hB_mul 1 1
    simp only [mul_one, one_mul] at h
    linear_combination -h
  have hDB_pow : ∀ d : ℕ, DB (a ^ (d + 1)) =
      ((d + 1 : ℕ) : PowerSeries B) * a ^ d * DB a := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, hB_mul, ih]
      push_cast
      ring
  have claim : ∀ p : Polynomial A, DB (Polynomial.aeval a p) =
      subst a (DA (p : PowerSeries A)) +
        subst a ((Polynomial.derivative p : Polynomial A) : PowerSeries A) * DB a := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.coe_add, hA_add, hB_add, hsubst_add]
      rw [ihp, ihq]
      ring
    | monomial d c =>
      rw [Polynomial.aeval_monomial]
      rcases d with _ | d
      · simp only [pow_zero, mul_one, Polynomial.monomial_zero_left, Polynomial.coe_C, hA_C]
        rw [hB_C, hsubst_C]
        simp [hsubst_zero]
      · have h1 : DB (algebraMap A (PowerSeries B) c * a ^ (d + 1)) =
            algebraMap A (PowerSeries B) (DA0 c) * a ^ (d + 1) +
              algebraMap A (PowerSeries B) c *
                (((d + 1 : ℕ) : PowerSeries B) * a ^ d * DB a) := by
          rw [hB_mul, hB_C, hDB_pow]
        rw [h1]
        have h2 : subst a (DA ((Polynomial.monomial (d + 1) c : Polynomial A) :
            PowerSeries A)) =
            algebraMap A (PowerSeries B) (DA0 c) * a ^ (d + 1) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
            Polynomial.coe_pow, Polynomial.coe_X, hA_mul, hA_C, hA_X_pow, mul_zero, add_zero,
            hsubst_mul, hsubst_C, hsubst_pow, PowerSeries.subst_X ha]
        have h3 : subst a ((Polynomial.derivative (Polynomial.monomial (d + 1) c) :
            Polynomial A) : PowerSeries A) =
            ((d + 1 : ℕ) : PowerSeries B) * algebraMap A (PowerSeries B) c * a ^ d := by
          rw [Polynomial.derivative_monomial]
          simp only [Nat.add_sub_cancel]
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
            Polynomial.coe_pow, Polynomial.coe_X, hsubst_mul, hsubst_C, hsubst_pow,
            PowerSeries.subst_X ha]
          simp [map_mul]
          ring
        rw [h2, h3]
        ring
  refine PowerSeries.ext fun k => ?_
  obtain ⟨m, hm⟩ := (ha.eventually_coeff_pow_eq_zero (k + 1)).exists_forall_of_atTop
  have htrunc : ∀ j ≤ k + 1, coeff j (subst a F) =
      coeff j (subst a ((trunc (m + 1) F : Polynomial A) : PowerSeries A)) := by
    intro j hj
    rw [coeff_subst' ha, coeff_subst' ha]
    refine finsum_congr fun d => ?_
    obtain hd | hd := lt_or_ge d m
    · rw [coeff_coe_trunc_of_lt (by omega)]
    · simp [hm d hd j hj]
  have hDAtrunc : ∀ j ≤ k + 1,
      coeff j (subst a (DA ((trunc (m + 1) F : Polynomial A) : PowerSeries A))) =
        coeff j (subst a (DA F)) := by
    intro j hj
    rw [coeff_subst' ha, coeff_subst' ha]
    refine finsum_congr fun d => ?_
    obtain hd | hd := lt_or_ge d m
    · congr 1
      rw [hA_coeff, hA_coeff, coeff_coe_trunc_of_lt (by omega)]
    · simp [hm d hd j hj]
  have hderivtrunc : ∀ j ≤ k + 1,
      coeff j (subst a ((Polynomial.derivative (trunc (m + 1) F) : Polynomial A) :
        PowerSeries A)) =
        coeff j (subst a (derivative F)) := by
    intro j hj
    rw [coeff_subst' ha, coeff_subst' ha]
    refine finsum_congr fun d => ?_
    obtain hd | hd := lt_or_ge d m
    · congr 1
      rw [Polynomial.coeff_coe, Polynomial.coeff_derivative, coeff_derivative,
        coeff_trunc, if_pos (show d + 1 < m + 1 by omega)]
    · simp [hm d hd j hj]
  rw [hB_coeff, htrunc k (by omega), ← hB_coeff, PowerSeries.subst_coe ha, claim]
  simp only [map_add, coeff_mul]
  rw [hDAtrunc k (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
  have hij' := Finset.mem_antidiagonal.mp hij
  congr 1
  exact hderivtrunc i (by omega)

/-- Two-term chain rule for the inner derivative of a substitution of a series over
`Polynomial R` into a series in `t` with coefficients in `(Polynomial R)[u]`. -/
theorem coeffwiseInnerDerivative_subst (F : PowerSeries (Polynomial R))
    (a : PowerSeries (Polynomial (Polynomial R))) (ha : HasSubst a) :
    coeffwiseInnerDerivative (subst a F) =
      subst a (coeffwiseUDerivative F) +
        subst a (derivative F) * coeffwiseInnerDerivative a := by
  have hinnerC : ∀ c : Polynomial R,
      innerCoefficientDerivative (Polynomial.C c) = Polynomial.C (Polynomial.derivative c) := by
    intro c
    refine Polynomial.ext fun i => ?_
    simp only [innerCoefficientDerivative_coeff, Polynomial.coeff_C]
    split_ifs <;> first | exact Polynomial.derivative_zero | exact Polynomial.derivative_C | simp [-Stacks.Polynomial.Bivariate.coeff_derivX]
  exact coeffwiseDeriv_subst_aux coeffwiseUDerivative coeffwiseInnerDerivative
    Polynomial.derivative innerCoefficientDerivative
    coeffwiseUDerivative_add coeffwiseUDerivative_mul coeffwiseUDerivative_coeff
    coeffwiseUDerivative_C coeffwiseUDerivative_X_pow
    coeffwiseInnerDerivative_add coeffwiseInnerDerivative_mul coeffwiseInnerDerivative_coeff
    (by intro c; simp only [PowerSeries.algebraMap_apply, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self_apply, coeffwiseInnerDerivative_C, hinnerC]) F a ha

/-- Two-term chain rule for the coefficientwise `u`-derivative of a substitution of a
series over `Polynomial R` into a series in `t` with coefficients in `Polynomial R`. -/
theorem coeffwiseUDerivative_subst_chain (F : PowerSeries (Polynomial R))
    (a : PowerSeries (Polynomial R)) (ha : HasSubst a) :
    coeffwiseUDerivative (subst a F) =
      subst a (coeffwiseUDerivative F) +
        subst a (derivative F) * coeffwiseUDerivative a := by
  exact coeffwiseDeriv_subst_aux coeffwiseUDerivative coeffwiseUDerivative
    Polynomial.derivative Polynomial.derivative
    coeffwiseUDerivative_add coeffwiseUDerivative_mul coeffwiseUDerivative_coeff
    coeffwiseUDerivative_C coeffwiseUDerivative_X_pow
    coeffwiseUDerivative_add coeffwiseUDerivative_mul coeffwiseUDerivative_coeff
    (by intro c; simp only [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
      coeffwiseUDerivative_C]) F a ha

/-- Chain rule for the inner derivative of the exponential of a substituted series. -/
theorem coeffwiseInnerDerivative_subst_exp [Algebra ℚ R]
    (a : PowerSeries (Polynomial (Polynomial R))) (ha : HasSubst a) :
    coeffwiseInnerDerivative (subst a (exp (Polynomial (Polynomial R)))) =
      subst a (exp (Polynomial (Polynomial R))) * coeffwiseInnerDerivative a := by
  have hexp0 : coeffwiseInnerDerivative (exp (Polynomial (Polynomial R))) = 0 := by
    refine PowerSeries.ext fun k => ?_
    rw [coeffwiseInnerDerivative_coeff, coeff_exp]
    refine Polynomial.ext fun i => ?_
    simp only [innerCoefficientDerivative_coeff, Polynomial.algebraMap_apply,
      Polynomial.coeff_C, Polynomial.coeff_zero]
    split_ifs <;> first | exact Polynomial.derivative_zero | exact Polynomial.derivative_C | simp [-Stacks.Polynomial.Bivariate.coeff_derivX]
  have hz : subst a (0 : PowerSeries (Polynomial (Polynomial R))) = 0 := by
    rw [← coe_substAlgHom ha, map_zero]
  have h := coeffwiseDeriv_subst_aux coeffwiseInnerDerivative coeffwiseInnerDerivative
    innerCoefficientDerivative innerCoefficientDerivative
    coeffwiseInnerDerivative_add coeffwiseInnerDerivative_mul coeffwiseInnerDerivative_coeff
    coeffwiseInnerDerivative_C coeffwiseInnerDerivative_X_pow
    coeffwiseInnerDerivative_add coeffwiseInnerDerivative_mul coeffwiseInnerDerivative_coeff
    (by intro c; simp only [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
      coeffwiseInnerDerivative_C]) (exp (Polynomial (Polynomial R))) a ha
  rw [hexp0, hz, zero_add, derivative_exp] at h
  exact h

