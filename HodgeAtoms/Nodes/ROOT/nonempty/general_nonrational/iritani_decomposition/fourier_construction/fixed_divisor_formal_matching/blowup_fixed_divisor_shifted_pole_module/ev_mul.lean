module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Tactic.Ring

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Partial fractions for a fixed denominator family are closed under multiplication by
the evaluation of a Laurent polynomial. This is the Laurent-polynomial analogue of
complex scaling and is what lets one multiply a principal part by the numerator of a
cleared-denominator expression. -/
theorem fixedDivisorBorelPartialFractions_ev_mul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ)
      (b : LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
      (f : LocalizedBorelLoopCohomology F ℂ),
      FixedDivisorBorelPartialFractions F denominator f →
      FixedDivisorBorelPartialFractions F denominator
        (fixedDivisorBorelLaurentEvaluation F b * f) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro denominator b f hf
  rw [fixedDivisorBorelPartialFractions_apply F] at hf ⊢
  obtain ⟨p, a, hpa⟩ := hf
  rw [fixedDivisorBorelPartialFractionPresentation_def F] at hpa
  obtain ⟨haunit, hfeq⟩ := hpa
  let ev := fixedDivisorBorelLaurentEvaluation F
  let lam := localizedLambda F
  have hpeval : ∀ q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (Polynomial.C b * q).sum (fun n c => ev c * lam ^ n) =
        ev b * q.sum (fun n c => ev c * lam ^ n) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q1 q2 h1 h2 =>
        rw [mul_add,
          Polynomial.sum_add_index _ _ _ (fun i => by simp) (fun n c d => by simp [map_add, add_mul]),
          Polynomial.sum_add_index _ _ _ (fun i => by simp) (fun n c d => by simp [map_add, add_mul]),
          h1, h2, mul_add]
    | monomial n c =>
        rw [Polynomial.C_mul_monomial, Polynomial.sum_monomial_index _ _ (by simp),
          Polynomial.sum_monomial_index _ _ (by simp), map_mul]
        exact mul_assoc _ _ _
  let a' : ℕ+ →₀ LaurentPolynomial (OrdinaryCohomologyRing F ℂ) :=
    Finsupp.onFinset a.support (fun k => b * a k) (fun k hk0 => by
      by_contra hmem
      exact hk0 (by simp [Finsupp.notMem_support_iff.mp hmem]))
  refine ⟨Polynomial.C b * p, a', ?_⟩
  rw [fixedDivisorBorelPartialFractionPresentation_def F]
  refine ⟨?_, ?_⟩
  · intro k hk
    exact haunit k (Finsupp.support_onFinset_subset hk)
  · have ha_sum : a'.sum (fun k c => ev c * Ring.inverse (denominator k)) =
        ∑ k ∈ a.support, ev (b * a k) * Ring.inverse (denominator k) :=
      Finsupp.sum_onFinset a.support (fun k => b * a k) _
        (fun k c => ev c * Ring.inverse (denominator k)) (fun i _ => by simp)
    rw [hfeq, mul_add, ha_sum, hpeval, Finsupp.sum]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, mul_assoc]

end HodgeAtoms
