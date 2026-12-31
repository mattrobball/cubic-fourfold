module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- A polynomial restriction has its ordinary Kirwan evaluation before and
after passage to the localized Borel ring. -/
@[blueprint "regular_fixed_divisor_kirwan_polynomial"]
theorem regularFixedDivisorKirwanPolynomial (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ (point : Subalgebra.center ℂ A) (p : Polynomial A),
      RegularFixedDivisorKirwanValue F point
        (p.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) (p.eval point.val) := by
  dsimp only
  intro point p
  exact ⟨1, p, by simp⟩

end HodgeAtoms
