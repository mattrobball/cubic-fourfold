module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_lambda_translate
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_lambda_translate_neg

public noncomputable section

namespace HodgeAtoms

/-- The coefficientwise extension of a linear map to Borel loop classes, bundled
as a linear map. -/
def borelLoopMapLM {A B : Type} [TopologicalSpace A] [MulAction ℂˣ A]
    [ContinuousSMul ℂˣ A] [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    (L : BorelCohomologyRing A ℂ →ₗ[ℂ] BorelCohomologyRing B ℂ) :
    BorelLoopCohomologyRing A ℂ →ₗ[ℂ] BorelLoopCohomologyRing B ℂ where
  toFun := borelLoopMap L
  map_add' := by
    intro p q
    ext n
    simp only [borelLoopMap_coeff, Polynomial.coeff_add, map_add]
  map_smul' := by
    intro c p
    ext n
    simp only [RingHom.id_apply, borelLoopMap_coeff, Polynomial.coeff_smul, map_smul]

/-- The equivariant parameter translation `e^{z∂λ}` on Borel loop classes of a
space with trivial `ℂˣ`-action, bundled as a linear map. -/
def borelLoopLambdaTranslateLM (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    BorelLoopCohomologyRing F ℂ →ₗ[ℂ] BorelLoopCohomologyRing F ℂ where
  toFun := borelLoopLambdaTranslate F htriv
  map_add' := map_add _
  map_smul' := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    have h1 : algebraMap ℂ (BorelLoopCohomologyRing F ℂ) c =
        Polynomial.C (ordinaryToBorelCohomology F htriv
          (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) c)) := by
      rw [AlgHom.commutes (ordinaryToBorelCohomology F htriv) c]
      simp
    simp only [RingHom.id_apply]
    rw [h1, borelLoopLambdaTranslate_C_ordinary]

/-- The negative equivariant parameter translation `e^{-z∂λ}` on Borel loop
classes of a space with trivial `ℂˣ`-action, bundled as a linear map. -/
def borelLoopLambdaTranslateNegLM (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    BorelLoopCohomologyRing F ℂ →ₗ[ℂ] BorelLoopCohomologyRing F ℂ where
  toFun := borelLoopLambdaTranslateNeg F htriv
  map_add' := map_add _
  map_smul' := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    have h1 : algebraMap ℂ (BorelLoopCohomologyRing F ℂ) c =
        Polynomial.C (ordinaryToBorelCohomology F htriv
          (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) c)) := by
      rw [AlgHom.commutes (ordinaryToBorelCohomology F htriv) c]
      simp
    simp only [RingHom.id_apply]
    rw [h1, borelLoopLambdaTranslateNeg_C_ordinary]


end HodgeAtoms
