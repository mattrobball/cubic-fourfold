module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.loop_linear_maps
import all HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.loop_linear_maps

public noncomputable section

namespace HodgeAtoms

/-- The bundled coefficientwise extension applies as `borelLoopMap`. -/
theorem borelLoopMapLM_apply {A B : Type} [TopologicalSpace A] [MulAction ℂˣ A]
    [ContinuousSMul ℂˣ A] [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    (L : BorelCohomologyRing A ℂ →ₗ[ℂ] BorelCohomologyRing B ℂ)
    (p : BorelLoopCohomologyRing A ℂ) :
    borelLoopMapLM L p = borelLoopMap L p :=
  by rfl

/-- The bundled positive translation applies as `borelLoopLambdaTranslate`. -/
theorem borelLoopLambdaTranslateLM_apply (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (p : BorelLoopCohomologyRing F ℂ) :
    borelLoopLambdaTranslateLM F htriv p = borelLoopLambdaTranslate F htriv p :=
  by rfl

/-- The bundled negative translation applies as `borelLoopLambdaTranslateNeg`. -/
theorem borelLoopLambdaTranslateNegLM_apply (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (p : BorelLoopCohomologyRing F ℂ) :
    borelLoopLambdaTranslateNegLM F htriv p = borelLoopLambdaTranslateNeg F htriv p :=
  by rfl

end HodgeAtoms
