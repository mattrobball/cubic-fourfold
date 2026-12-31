module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.monomial
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.zero
import Mathlib.Algebra.Polynomial.Eval.Degree

public section
namespace HodgeAtoms

/-- Expansions at inverse lambda zero are compatible with finite sums. -/
theorem centerInverseLambdaExpansion_finset (F : Type) [TopologicalSpace F] {I : Type} :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (s : Finset I) (x : I → LocalizedBorelLoopCohomology F ℂ)
      (g : I → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      (∀ i ∈ s, CenterInverseLambdaExpansion F (x i) (g i)) →
        CenterInverseLambdaExpansion F (∑ i ∈ s, x i) (∑ i ∈ s, g i) := by
  classical
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro s x g h
  induction s using Finset.induction_on with
  | empty => simpa using centerInverseLambdaExpansion_zero F
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simpa only [one_smul] using centerInverseLambdaExpansion_add_smul F _ _ _ _ 1
      (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The polynomial part of the restriction expands in negative powers of the
inverse parameter. Reversing the character multiplies coefficient n by (-1)^n. -/
theorem centerInverseLambdaExpansion_signedPolynomial (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) (neg : Bool),
      let q := if neg then p.comp (-Polynomial.X) else p
      ∃ g : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        CenterInverseLambdaExpansion F
          (p.sum fun n b => fixedDivisorBorelLaurentEvaluation F b * localizedLambda F ^ n) g ∧
        ∀ j : ℤ, (∑ i ∈ q.support, HahnSeries.single (-(i : ℤ)) (q.coeff i)).coeff j =
          (if neg then (-1 : ℂ) else 1) ^ j • g.coeff j := by
  classical
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro p neg q
  refine ⟨∑ i ∈ p.support, HahnSeries.single (-(i : ℤ)) (p.coeff i), ?_, ?_⟩
  · unfold Polynomial.sum
    apply centerInverseLambdaExpansion_finset F
    intro i _
    have h := centerInverseLambdaExpansion_monomial F 1 i
    rw [map_one, one_mul, map_one] at h
    refine centerInverseLambdaExpansion_laurent_mul F _ _ _ _ ?_ h
    intro n
    simp only [HahnSeries.coeff_single]
    split <;> simp
  intro j
  cases neg
  · simp [q]
  have hc (i : ℕ) : q.coeff i = p.coeff i * (-1) ^ i := by
    have hh (R : Type) [Ring R] : (-Polynomial.X : Polynomial R) =
        Polynomial.C (-1) * Polynomial.X := by
      apply Polynomial.ext
      intro n
      rw [Polynomial.coeff_neg, Polynomial.coeff_C_mul, neg_one_mul]
    have he := hh (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
    change (p.comp (-Polynomial.X)).coeff i = _
    rw [he, Polynomial.comp_C_mul_X_coeff]
  have hs : q.support = p.support := by
    ext i
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, hc]
    rcases Nat.even_or_odd i with h | h
    · simp [h.neg_one_pow]
    · simp [h.neg_one_pow]
  rw [hs, HahnSeries.coeff_sum, HahnSeries.coeff_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single, hc]
  by_cases hj : j = -(i : ℤ)
  · subst j
    simp only [if_pos rfl, zpow_neg, zpow_natCast]
    have hsign {R : Type} [Ring R] [Module ℂ R] (x : R) :
        x * (-1 : R) ^ i = ((-1 : ℂ) ^ i)⁻¹ • x := by
      rcases Nat.even_or_odd i with h | h
      · simp [h.neg_one_pow]
      · simp [h.neg_one_pow]
    exact hsign _
  · simp [hj]

end HodgeAtoms
