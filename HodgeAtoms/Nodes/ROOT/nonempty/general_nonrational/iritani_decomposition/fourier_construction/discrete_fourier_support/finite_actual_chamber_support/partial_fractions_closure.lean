module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finsupp.SMul

public noncomputable section

open CategoryTheory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

/-- The fixed-divisor Laurent evaluation is complex-linear. -/
theorem fixedDivisorBorelLaurentEvaluation_smul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (c : ℂ) (b : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      fixedDivisorBorelLaurentEvaluation F (c • b) =
        c • fixedDivisorBorelLaurentEvaluation F b := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro c b
  induction b using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      rw [smul_add, map_add, map_add, hp, hq, smul_add]
  | C_mul_T n a =>
      have hC : c • LaurentPolynomial.C a = LaurentPolynomial.C (c • a) := by
        ext x
        simp [LaurentPolynomial.C_apply]
      have hsmul : c • (LaurentPolynomial.C a * LaurentPolynomial.T n) =
          (c • LaurentPolynomial.C a) * LaurentPolynomial.T n := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]
      simp only [hsmul, hC, map_mul, (fixedDivisorBorelLaurentEvaluation_spec F).1, map_smul]
      exact Algebra.smul_mul_assoc c (embedOrdinaryToLocalized F a)
        (fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T n))

/-- Scaling a polynomial evaluation by a complex scalar. -/
theorem polynomial_sum_smul_eval₂ (F : Type) [TopologicalSpace F] (c : ℂ)
    (p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    (c • p).eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
      c • p.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [smul_add, Polynomial.eval₂_add, hp, hq, smul_add]
  | monomial n b =>
      rw [Polynomial.smul_monomial]
      simp only [Polynomial.eval₂_monomial, fixedDivisorBorelLaurentEvaluation_smul F c b,
        smul_mul_assoc]

/-- Partial fractions for a fixed denominator family are closed under complex scaling. -/
theorem fixedDivisorBorelPartialFractions_smul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ)
      (c : ℂ) (f : LocalizedBorelLoopCohomology F ℂ),
      FixedDivisorBorelPartialFractions F denominator f →
      FixedDivisorBorelPartialFractions F denominator (c • f) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro denominator c f hf
  rw [fixedDivisorBorelPartialFractions_apply F] at hf ⊢
  obtain ⟨p, a, hpa⟩ := hf
  rw [fixedDivisorBorelPartialFractionPresentation_def F] at hpa
  obtain ⟨haunit, hfeq⟩ := hpa
  refine ⟨c • p, c • a, ?_⟩
  rw [fixedDivisorBorelPartialFractionPresentation_def F]
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [Finsupp.mem_support_iff] at hk
    apply haunit k
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hk
    rw [Finsupp.smul_apply, h0, smul_zero]
  · let ev := fixedDivisorBorelLaurentEvaluation F
    let lam := localizedLambda F
    have hp_eval : ((c • p).sum (fun n b => ev b * lam ^ n)) =
        c • p.sum (fun n b => ev b * lam ^ n) := by
      rw [← Polynomial.eval₂_eq_sum, ← Polynomial.eval₂_eq_sum]
      exact polynomial_sum_smul_eval₂ F c p
    have ha_sum : ((c • a).sum (fun k b => ev b * Ring.inverse (denominator k))) =
        c • a.sum (fun k b => ev b * Ring.inverse (denominator k)) := by
      rw [Finsupp.sum_smul_index' (by intro k; simp)]
      have hterm : ∀ k x, ev (c • x) * Ring.inverse (denominator k) =
          c • (ev x * Ring.inverse (denominator k)) := by
        intro k x
        rw [fixedDivisorBorelLaurentEvaluation_smul F c x, smul_mul_assoc]
      simp only [hterm]
      change ∑ x ∈ a.support, c • (ev (a x) * Ring.inverse (denominator x)) =
        c • ∑ x ∈ a.support, (ev (a x) * Ring.inverse (denominator x))
      rw [Finset.smul_sum]
    rw [hfeq, smul_add, hp_eval, ha_sum]

/-- Multiplying a partial fractions presentation by `λ` preserves the form when each
denominator is `λ - ev(root k)` with central roots. -/
theorem fixedDivisorBorelPartialFractions_lambda_mul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ)
      (root : ℕ+ → LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (∀ k b, Commute b (root k)) →
      (∀ k, denominator k = localizedLambda F - fixedDivisorBorelLaurentEvaluation F (root k)) →
      (∀ k, IsUnit (denominator k)) →
      ∀ f : LocalizedBorelLoopCohomology F ℂ,
        FixedDivisorBorelPartialFractions F denominator f →
        FixedDivisorBorelPartialFractions F denominator (localizedLambda F * f) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro denominator root hroot hden hunit f hf
  rw [fixedDivisorBorelPartialFractions_apply F] at hf ⊢
  obtain ⟨p, a, hpa⟩ := hf
  rw [fixedDivisorBorelPartialFractionPresentation_def F] at hpa
  obtain ⟨haunit, hfeq⟩ := hpa
  let ev := fixedDivisorBorelLaurentEvaluation F
  let lam := localizedLambda F
  let S : LaurentPolynomial (OrdinaryCohomologyRing F ℂ) := a.sum fun _ b => b
  let p' : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    p * Polynomial.X + Polynomial.C S
  let a' : ℕ+ →₀ LaurentPolynomial (OrdinaryCohomologyRing F ℂ) :=
    Finsupp.onFinset a.support (fun k => a k * root k) (fun k hk => by
      by_contra hmem
      have h0 : a k = 0 := Finsupp.notMem_support_iff.mp hmem
      simp [h0] at hk)
  refine ⟨p', a', ?_⟩
  rw [fixedDivisorBorelPartialFractionPresentation_def F]
  refine ⟨?_, ?_⟩
  · intro k hk
    exact hunit k
  · have hlam_comm : ∀ x : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
        Commute (ev x) lam := by
      intro x
      change ev x * localizedLambda F = localizedLambda F * ev x
      rw [localizedLambda_def]
      exact (Algebra.commutes _ _).symm
    have hpeval_comm : ∀ q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        Commute (q.eval₂ ev lam) lam := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p1 p2 hp hq =>
          rw [Polynomial.eval₂_add]
          exact hp.add_left hq
      | monomial n b =>
          rw [Polynomial.eval₂_monomial]
          exact (hlam_comm b).mul_left ((Commute.refl lam).pow_left n)
    have hp_eval : p'.eval₂ ev lam = lam * p.eval₂ ev lam + ev S := by
      simp only [p', Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul_X]
      rw [(hpeval_comm p).eq]
    have hS : ev S = ∑ k ∈ a.support, ev (a k) := by
      dsimp [S]
      rw [Finsupp.sum]
      rw [map_sum]
    have ha_sum : a'.sum (fun k b => ev b * Ring.inverse (denominator k)) =
        ∑ k ∈ a.support, ev (a k * root k) * Ring.inverse (denominator k) := by
      classical
      rw [Finsupp.sum]
      have hsupp : a'.support ⊆ a.support := by
        intro k hk
        by_contra hmem
        have h0 : a k = 0 := Finsupp.notMem_support_iff.mp hmem
        exact (Finsupp.mem_support_iff.mp hk) (by simp [a', Finsupp.onFinset_apply, h0])
      rw [Finset.sum_subset hsupp]
      · apply Finset.sum_congr rfl
        intro k hk
        simp only [a', Finsupp.onFinset_apply]
      · intro k hk hnot
        simp [Finsupp.notMem_support_iff.mp hnot]
    have hsum_lambda : lam * a.sum (fun k b => ev b * Ring.inverse (denominator k)) =
        ev S + a'.sum (fun k b => ev b * Ring.inverse (denominator k)) := by
      rw [Finsupp.sum, Finset.mul_sum, hS, ha_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hlam_k : lam = denominator k + ev (root k) := by
        rw [hden k]
        abel
      calc
        lam * (ev (a k) * Ring.inverse (denominator k))
            = (lam * ev (a k)) * Ring.inverse (denominator k) := by rw [mul_assoc]
        _ = (ev (a k) * lam) * Ring.inverse (denominator k) := by
            rw [(hlam_comm (a k)).eq]
        _ = ev (a k) * (lam * Ring.inverse (denominator k)) := by rw [mul_assoc]
        _ = ev (a k) * ((denominator k + ev (root k)) *
              Ring.inverse (denominator k)) := by rw [hlam_k]
        _ = ev (a k) * (1 + ev (root k) * Ring.inverse (denominator k)) := by
            rw [add_mul, Ring.mul_inverse_cancel _ (hunit k)]
        _ = ev (a k) + ev (a k) * ev (root k) * Ring.inverse (denominator k) := by
            rw [mul_add, mul_one, mul_assoc]
        _ = ev (a k) + ev (a k * root k) * Ring.inverse (denominator k) := by
            rw [map_mul]
    have hp_sum_eq : p.sum (fun n b => ev b * lam ^ n) = p.eval₂ ev lam :=
      Polynomial.eval₂_eq_sum.symm
    have hp'_sum_eq : p'.sum (fun n b => ev b * lam ^ n) = p'.eval₂ ev lam :=
      Polynomial.eval₂_eq_sum.symm
    rw [hfeq, mul_add, hp_sum_eq, hsum_lambda, hp'_sum_eq, hp_eval]
    abel

/-- Partial fractions are closed under multiplication by complex polynomials in `λ`. -/
theorem fixedDivisorBorelPartialFractions_polynomial_mul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ)
      (root : ℕ+ → LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (∀ k b, Commute b (root k)) →
      (∀ k, denominator k = localizedLambda F - fixedDivisorBorelLaurentEvaluation F (root k)) →
      (∀ k, IsUnit (denominator k)) →
      ∀ (P : Polynomial ℂ) (f : LocalizedBorelLoopCohomology F ℂ),
        FixedDivisorBorelPartialFractions F denominator f →
        FixedDivisorBorelPartialFractions F denominator
          (Polynomial.aeval (localizedLambda F) P * f) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro denominator root hroot hden hunit P f hf
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      rw [map_add, add_mul]
      exact fixedDivisorBorelPartialFractions_add F denominator _ _ hP hQ
  | monomial n c =>
      rw [Polynomial.aeval_monomial]
      have hc : FixedDivisorBorelPartialFractions F denominator (c • f) :=
        fixedDivisorBorelPartialFractions_smul F denominator c f hf
      have hlamn : ∀ n : ℕ, FixedDivisorBorelPartialFractions F denominator
          (localizedLambda F ^ n * (c • f)) := by
        intro n
        induction n with
        | zero => simpa using hc
        | succ n ih =>
            rw [pow_succ', mul_assoc]
            exact fixedDivisorBorelPartialFractions_lambda_mul F denominator root
              hroot hden hunit _ ih
      have hsc : (algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) c *
            localizedLambda F ^ n) * f =
          localizedLambda F ^ n * (c • f) := by
        rw [Algebra.smul_def c f, Algebra.commutes c (localizedLambda F ^ n), mul_assoc]
      rw [hsc]
      exact hlamn n

end HodgeAtoms
