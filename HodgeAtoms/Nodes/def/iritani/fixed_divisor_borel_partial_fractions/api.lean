module

public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions
import all HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Unfolding equation for `FixedDivisorBorelPartialFractions`: it is the
existence of a polynomial part and a finitely supported residue family. -/
theorem fixedDivisorBorelPartialFractions_apply (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ)
      (f : LocalizedBorelLoopCohomology F ℂ),
      FixedDivisorBorelPartialFractions F denominator f =
        ∃ p a, FixedDivisorBorelPartialFractionPresentation F denominator f p a := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro denominator f
  rfl

/-- A partial fraction presentation supplies the partial fractions predicate. -/
theorem fixedDivisorBorelPartialFractions_of_presentation (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ)
      (f : LocalizedBorelLoopCohomology F ℂ)
      (p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (a : ℕ+ →₀ LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      FixedDivisorBorelPartialFractionPresentation F denominator f p a →
      FixedDivisorBorelPartialFractions F denominator f := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro denominator f p a h
  rw [fixedDivisorBorelPartialFractions_apply F]
  exact ⟨p, a, h⟩

/-- Zero has the partial fractions form with empty polynomial part and residues. -/
theorem fixedDivisorBorelPartialFractions_zero (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ,
      FixedDivisorBorelPartialFractions F denominator 0 := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro denominator
  rw [fixedDivisorBorelPartialFractions_apply F]
  refine ⟨0, 0, ?_⟩
  rw [fixedDivisorBorelPartialFractionPresentation_def F]
  simp

/-- Partial fractions are closed under addition for a fixed denominator family. -/
theorem fixedDivisorBorelPartialFractions_add (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ)
      (f f' : LocalizedBorelLoopCohomology F ℂ),
      FixedDivisorBorelPartialFractions F denominator f →
      FixedDivisorBorelPartialFractions F denominator f' →
      FixedDivisorBorelPartialFractions F denominator (f + f') := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro denominator f f' hf hf'
  rw [fixedDivisorBorelPartialFractions_apply F] at hf hf'
  obtain ⟨p, a, hpa⟩ := hf
  obtain ⟨q, b, hqb⟩ := hf'
  rw [fixedDivisorBorelPartialFractionPresentation_def F] at hpa hqb
  obtain ⟨hp, hfa⟩ := hpa
  obtain ⟨hq, hfb⟩ := hqb
  rw [fixedDivisorBorelPartialFractions_apply F]
  refine ⟨p + q, a + b, ?_⟩
  rw [fixedDivisorBorelPartialFractionPresentation_def F]
  refine ⟨?_, ?_⟩
  · intro k hk
    have hk' : k ∈ a.support ∪ b.support := Finsupp.support_add hk
    rcases Finset.mem_union.mp hk' with h | h
    · exact hp k h
    · exact hq k h
  · have hpadd : (p + q).sum (fun n c => fixedDivisorBorelLaurentEvaluation F c *
        localizedLambda F ^ n) =
        p.sum (fun n c => fixedDivisorBorelLaurentEvaluation F c * localizedLambda F ^ n) +
        q.sum (fun n c => fixedDivisorBorelLaurentEvaluation F c * localizedLambda F ^ n) :=
      Polynomial.sum_add_index p q _ (fun i => by simp) (fun a b1 b2 => by simp [add_mul])
    have haadd : (a + b).sum (fun k c => fixedDivisorBorelLaurentEvaluation F c *
        Ring.inverse (denominator k)) =
        a.sum (fun k c => fixedDivisorBorelLaurentEvaluation F c *
          Ring.inverse (denominator k)) +
        b.sum (fun k c => fixedDivisorBorelLaurentEvaluation F c *
          Ring.inverse (denominator k)) :=
      Finsupp.sum_add_index' (fun k => by simp) (fun k x y => by simp [add_mul])
    rw [hfa, hfb]
    rw [show
      (p.sum (fun n c => fixedDivisorBorelLaurentEvaluation F c * localizedLambda F ^ n) +
          a.sum (fun k c => fixedDivisorBorelLaurentEvaluation F c *
            Ring.inverse (denominator k))) +
        (q.sum (fun n c => fixedDivisorBorelLaurentEvaluation F c * localizedLambda F ^ n) +
          b.sum (fun k c => fixedDivisorBorelLaurentEvaluation F c *
            Ring.inverse (denominator k))) =
      (p.sum (fun n c => fixedDivisorBorelLaurentEvaluation F c * localizedLambda F ^ n) +
          q.sum (fun n c => fixedDivisorBorelLaurentEvaluation F c * localizedLambda F ^ n)) +
        (a.sum (fun k c => fixedDivisorBorelLaurentEvaluation F c *
            Ring.inverse (denominator k)) +
          b.sum (fun k c => fixedDivisorBorelLaurentEvaluation F c *
            Ring.inverse (denominator k))) from by abel]
    rw [← hpadd, ← haadd]

/-- A polynomial term has the partial fractions form. -/
theorem fixedDivisorBorelPartialFractions_of_polynomial (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ) (n : ℕ)
      (b : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      FixedDivisorBorelPartialFractions F denominator
        (fixedDivisorBorelLaurentEvaluation F b * localizedLambda F ^ n) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro denominator n b
  rw [fixedDivisorBorelPartialFractions_apply F]
  refine ⟨Polynomial.monomial n b, 0, ?_⟩
  rw [fixedDivisorBorelPartialFractionPresentation_def F]
  refine ⟨by simp, ?_⟩
  simp

/-- A single shifted pole term has the partial fractions form when its
denominator is a unit. -/
theorem fixedDivisorBorelPartialFractions_of_pole (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ) (k : ℕ+)
      (b : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      IsUnit (denominator k) →
      FixedDivisorBorelPartialFractions F denominator
        (fixedDivisorBorelLaurentEvaluation F b * Ring.inverse (denominator k)) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro denominator k b hk
  rw [fixedDivisorBorelPartialFractions_apply F]
  refine ⟨0, Finsupp.single k b, ?_⟩
  rw [fixedDivisorBorelPartialFractionPresentation_def F]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [Finsupp.mem_support_single] at hj
    rw [hj.1]
    exact hk
  · simp [Finsupp.sum_single_index]

/-- A finite sum of partial fractions is a partial fraction. -/
theorem fixedDivisorBorelPartialFractions_finset_sum (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ) {ι : Type*}
      (s : Finset ι) (f : ι → LocalizedBorelLoopCohomology F ℂ),
      (∀ i ∈ s, FixedDivisorBorelPartialFractions F denominator (f i)) →
      FixedDivisorBorelPartialFractions F denominator (∑ i ∈ s, f i) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro denominator ι s f h
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fixedDivisorBorelPartialFractions_zero F denominator
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact fixedDivisorBorelPartialFractions_add F denominator _ _
        (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end HodgeAtoms
