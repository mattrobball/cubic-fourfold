module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import Mathlib.NumberTheory.Cyclotomic.Basic

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- A rational fixed restriction is regular at the Kirwan substitution and
has the given value if it admits a numerator with a central denominator
invertible both in localized Borel cohomology and after substitution. -/
@[blueprint "regular_fixed_divisor_kirwan_value"]
def RegularFixedDivisorKirwanValue (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    Subalgebra.center ℂ A → LocalizedBorelLoopCohomology F ℂ → A → Prop := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := private_decl% (trivialTorusAction_continuousSMul F)
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let ev := fixedDivisorBorelLaurentEvaluation F
  let equivariant (p : Polynomial A) := p.eval₂ ev (localizedLambda F)
  exact fun point f value =>
    ∃ (s : Polynomial (Subalgebra.center ℂ A)) (p : Polynomial A),
      let denominator := s.map (Subalgebra.center ℂ A).val.toRingHom
      IsUnit (equivariant denominator) ∧ IsUnit (denominator.eval point.val) ∧
      equivariant denominator * f = equivariant p ∧
      denominator.eval point.val * value = p.eval point.val

end HodgeAtoms
