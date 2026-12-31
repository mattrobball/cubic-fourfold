module

public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import all HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Unfolding equation for `CenterInverseLambdaExpansion`: an expansion is a central
polynomial denominator with unit leading coefficient, whose value at the localized
equivariant parameter lambda is a unit with product against the class equal to the
numerator value at lambda, and clearing the Laurent series coefficient by coefficient. -/
theorem centerInverseLambdaExpansion_iff (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (x : LocalizedBorelLoopCohomology F ℂ)
      (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      CenterInverseLambdaExpansion F x e ↔
        ∃ (s : Polynomial (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))))
          (p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
          let den := s.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom
          IsUnit s.leadingCoeff ∧
          IsUnit (den.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) ∧
          den.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * x =
            p.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) ∧
          ∀ n : ℤ, den.sum (fun k a => a * e.coeff (n + k)) =
            if n ≤ 0 then p.coeff (-n).toNat else 0 := by
  intro x e
  unfold CenterInverseLambdaExpansion
  rfl

end HodgeAtoms
