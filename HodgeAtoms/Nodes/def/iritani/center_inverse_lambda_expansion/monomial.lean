module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api

public section

namespace HodgeAtoms

/-- The class `a λ ^ n`, with `a` an ordinary class, has at `1 / λ = 0` the expansion with the
single term `a` at the power `-n` of `1 / λ`. -/
@[blueprint "center_inverse_lambda_expansion.monomial"]
theorem centerInverseLambdaExpansion_monomial (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (a : OrdinaryCohomologyRing F ℂ) (n : ℕ),
      CenterInverseLambdaExpansion F
        (embedOrdinaryToLocalized F a * localizedLambda F ^ n)
        (HahnSeries.single (-(n : ℤ)) (LaurentPolynomial.C a)) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro a n
  refine (centerInverseLambdaExpansion_iff F _ _).mpr
    ⟨1, Polynomial.monomial n (LaurentPolynomial.C a), by simp, by simp, ?_, fun m => ?_⟩
  · rw [Polynomial.map_one, Polynomial.eval₂_one, one_mul, Polynomial.eval₂_monomial,
      (fixedDivisorBorelLaurentEvaluation_spec F).1 a]
  · rw [Polynomial.map_one, ← Polynomial.C_1]
    refine (Polynomial.sum_C_index (by rw [zero_mul])).trans ?_
    rw [one_mul, Polynomial.coeff_monomial,
      HahnSeries.coeff_single, Nat.cast_zero, add_zero]
    try rw [Finsupp.single_apply]
    by_cases hm : m ≤ 0
    · rw [ite_eq_left hm]
      by_cases hmn : m = -(n : ℤ)
      · rw [ite_eq_left hmn, ite_eq_left (show n = (-m).toNat by omega)]
      · rw [ite_eq_right hmn, ite_eq_right (show ¬ n = (-m).toNat by omega)]
    · rw [ite_eq_right hm, ite_eq_right (show ¬ m = -(n : ℤ) by omega)]

end HodgeAtoms
