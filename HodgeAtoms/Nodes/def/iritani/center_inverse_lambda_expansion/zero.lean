module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.api

public section

namespace HodgeAtoms

/-- The zero class has the zero expansion at `1 / λ = 0`. -/
@[blueprint "center_inverse_lambda_expansion.zero"]
theorem centerInverseLambdaExpansion_zero (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    CenterInverseLambdaExpansion F 0 0 := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  refine (centerInverseLambdaExpansion_iff F 0 0).mpr ⟨1, 0, by simp, by simp, by simp, fun n => ?_⟩
  simp [Polynomial.sum]

end HodgeAtoms
