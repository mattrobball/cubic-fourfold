module

public import Mathlib.RingTheory.LaurentSeries
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import Mathlib.NumberTheory.Cyclotomic.Basic

public noncomputable section

open CategoryTheory
namespace HodgeAtoms

/-- Mark the expansion at inverse λ = 0 by clearing a denominator with unit
leading coefficient. For a homogeneous rational coefficient this is the
expansion in z/λ, before applying the stationary prescription. -/
@[blueprint "center_inverse_lambda_expansion"]
def CenterInverseLambdaExpansion (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    LocalizedBorelLoopCohomology F ℂ → LaurentSeries A → Prop := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := private_decl% (trivialTorusAction_continuousSMul F)
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let ev := fixedDivisorBorelLaurentEvaluation F
  let value (p : Polynomial A) := p.eval₂ ev (localizedLambda F)
  exact fun f expansion =>
    ∃ (s : Polynomial (Subalgebra.center ℂ A)) (p : Polynomial A),
      let den := s.map (Subalgebra.center ℂ A).val.toRingHom
      IsUnit s.leadingCoeff ∧ IsUnit (value den) ∧ value den * f = value p ∧
      ∀ n : ℤ, den.sum (fun k a => a * expansion.coeff (n + k)) =
        if n ≤ 0 then p.coeff (-n).toNat else 0

end HodgeAtoms
