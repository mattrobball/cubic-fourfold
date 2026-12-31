module

public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
import all HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation

public section

open CategoryTheory

namespace HodgeAtoms

/-- Unfolding equation for `FixedDivisorBorelPartialFractionPresentation`. -/
theorem fixedDivisorBorelPartialFractionPresentation_def (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let ev := fixedDivisorBorelLaurentEvaluation F
    ∀ (denominator : (k : ℕ+) → LocalizedBorelLoopCohomology F ℂ)
      (f : LocalizedBorelLoopCohomology F ℂ)
      (p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (a : ℕ+ →₀ LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      FixedDivisorBorelPartialFractionPresentation F denominator f p a =
        ((∀ k ∈ a.support, IsUnit (denominator k)) ∧
        f = p.sum (fun n b => ev b * localizedLambda F ^ n) +
          a.sum (fun k b => ev b * Ring.inverse (denominator k))) := by
  intro ev denominator f p a
  rfl

end HodgeAtoms
