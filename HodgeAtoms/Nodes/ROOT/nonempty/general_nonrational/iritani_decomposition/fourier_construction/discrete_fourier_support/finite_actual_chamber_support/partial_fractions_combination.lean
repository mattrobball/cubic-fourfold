module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.partial_fractions_closure

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- Fixed-divisor partial fractions are closed under finite sums of polynomial-in-lambda
multiples when the denominators are `lambda - ev(root k)` with commuting roots and all
denominators units. -/
theorem fixedDivisorBorelPartialFractions_finset_aeval_mul
    (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ)
      (root : ℕ+ → LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (∀ k b, Commute b (root k)) →
      (∀ k, denominator k = localizedLambda F -
        fixedDivisorBorelLaurentEvaluation F (root k)) →
      (∀ k, IsUnit (denominator k)) →
      ∀ {ι : Type} (s : Finset ι) (P : ι → Polynomial ℂ)
        (f : ι → LocalizedBorelLoopCohomology F ℂ),
        (∀ i ∈ s, FixedDivisorBorelPartialFractions F denominator (f i)) →
        FixedDivisorBorelPartialFractions F denominator
          (∑ i ∈ s, Polynomial.aeval (localizedLambda F) (P i) * f i) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro denominator root hroot hden hunit ι s P f hf
  refine fixedDivisorBorelPartialFractions_finset_sum F denominator s
    (fun i => Polynomial.aeval (localizedLambda F) (P i) * f i) ?_
  intro i hi
  exact fixedDivisorBorelPartialFractions_polynomial_mul F denominator root
    hroot hden hunit (P i) (f i) (hf i hi)

end HodgeAtoms
