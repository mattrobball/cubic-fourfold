module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.monomial
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.divide
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic

public section
namespace HodgeAtoms

/-- The geometric expansion at inverse lambda zero of a central linear pole. -/
theorem centerInverseLambdaExpansion_linearPole (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ c : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      IsUnit (localizedLambda F - fixedDivisorBorelLaurentEvaluation F c.val) →
      ∃ g : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        CenterInverseLambdaExpansion F
          (Ring.inverse (localizedLambda F - fixedDivisorBorelLaurentEvaluation F c.val)) g ∧
        ∀ n : ℤ, g.coeff n = if 1 ≤ n then c.val ^ (n-1).toNat else 0 := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro c hc
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let e : A := c.val + LaurentPolynomial.T 1
  let g := divisorTransformPoleExpansion e 1
  have he : e - (((1 : ℕ+) : ℕ) : A) * LaurentPolynomial.T 1 = c.val := by simp [e]
  refine ⟨g,?_,fun n => by rw [divisorTransformPoleExpansion_coeff, he]⟩
  letI : CommRing (Subalgebra.center ℂ A) := inferInstance
  let P : Polynomial (Subalgebra.center ℂ A) :=
    (Polynomial.X : Polynomial (Subalgebra.center ℂ A)) - Polynomial.C (R := ↥(Subalgebra.center ℂ A)) c
  have hev : (P.map (Subalgebra.center ℂ A).val.toRingHom).eval₂
      (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
      localizedLambda F - fixedDivisorBorelLaurentEvaluation F c.val := by
    unfold P
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rfl
  refine centerInverseLambdaExpansion_divide F P 1 _ 1 g ?_ (by rw [hev]; exact hc)
    ?_ ?_ ?_
  · simp [P, Polynomial.leadingCoeff_X_sub_C]
  · rw [hev, Ring.mul_inverse_cancel _ hc]
  · simpa using centerInverseLambdaExpansion_monomial F 1 0
  intro n
  have hm := divisorTransformPoleExpansion_mul e 1
  rw [he] at hm
  have h := congrArg (fun f : LaurentSeries A => f.coeff n) hm
  change (HahnSeries.single (-1) (1 : A) * g).coeff n =
    (1 + g * HahnSeries.single 0 c.val).coeff n at h
  rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, HahnSeries.coeff_add,
    HahnSeries.coeff_mul_single_zero] at h
  unfold P
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, sub_eq_add_neg, ← map_neg,
    Polynomial.sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul ..),
    Polynomial.sum_X_index (zero_mul _), Polynomial.sum_C_index
      (f := fun (k : ℕ) (a : A) => a * g.coeff (n + (k : ℤ))) (zero_mul _)]
  change 1 * g.coeff (n + ((1 : ℕ) : ℤ)) + (-c.val) * g.coeff (n + ((0 : ℕ) : ℤ)) = _
  rw [Nat.cast_one, Nat.cast_zero, add_zero, one_mul, h,
    Subalgebra.mem_center_iff.mp c.property (g.coeff n), add_assoc, ← add_mul,
    add_neg_cancel, zero_mul, add_zero]

end HodgeAtoms
