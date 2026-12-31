module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Evaluate the polynomial part and all ordinary Laurent residues at their
geometric normal factors in the localized Borel loop cohomology of a fixed locus. -/
@[blueprint "fixed_divisor_borel_partial_fractions"]
def FixedDivisorBorelPartialFractions (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ((k : ℕ+) → LocalizedBorelLoopCohomology F ℂ) → LocalizedBorelLoopCohomology F ℂ → Prop := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := private_decl% (trivialTorusAction_continuousSMul F)
  exact fun denominator f =>
    ∃ (p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (a : ℕ+ →₀ LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      FixedDivisorBorelPartialFractionPresentation F denominator f p a

/-- A partial fraction expression supplies a polynomial and a residue family. -/
theorem fixedDivisorBorelPartialFractions_exists (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ denominator f, FixedDivisorBorelPartialFractions F denominator f →
      ∃ p a, FixedDivisorBorelPartialFractionPresentation F denominator f p a := by
  intro denominator f h
  exact h

end HodgeAtoms
