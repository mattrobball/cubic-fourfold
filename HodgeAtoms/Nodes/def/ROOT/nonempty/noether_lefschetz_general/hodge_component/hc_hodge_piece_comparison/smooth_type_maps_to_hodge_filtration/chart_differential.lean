module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Hodge.HolomorphicPoincare
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TopologicalSpace
open scoped Manifold

namespace HodgeAtoms

/-- In the distinguished holomorphic chart at `z`, real exterior differentiation of the evaluated
form gives the evaluation of the holomorphic derivative, with the covectors restricted to
real scalars. -/
@[blueprint "holomorphic_de_rham_real_chart_differential"]
theorem holomorphicDeRhamRealChartDifferential
    (X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (U : (Opens (TopCat.of (ComplexPoint X)))ᵒᵖ) (z : ComplexPoint X) (a : ℕ)
    (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) a)
    {y : Fin d → ℂ} (hy : y ∈ chartSectionDomain X d U z) :
    extDerivWithin (fun w => (chartEvaluation X d U z a θ w).restrictScalars ℝ)
        (chartSectionDomain X d U z) y =
      (chartEvaluation X d U z (a + 1)
        (Algebra.DeRham.differential ℂ (OpenHolomorphicFunctions X d U) a θ) y).restrictScalars ℝ := by
  let S := chartSectionDomain X d U z
  let f := chartEvaluation X d U z a θ
  let R : ((Fin d → ℂ) [⋀^Fin a]→L[ℂ] ℂ) →L[ℝ]
      ((Fin d → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.restrictScalarsLI ℝ).toContinuousLinearMap
  have hC : DifferentiableAt ℂ f y :=
    ((analyticOnNhd_chartEvaluation X d U z a θ) y hy).differentiableAt
  have hR : DifferentiableAt ℝ (fun w => (f w).restrictScalars ℝ) y :=
    R.differentiableAt.comp y (hC.restrictScalars ℝ)
  have hS : IsOpen S := isOpen_chartSectionDomain X d U z
  have hSC : UniqueDiffWithinAt ℂ S y := hS.uniqueDiffWithinAt hy
  have hSR : UniqueDiffWithinAt ℝ S y := hS.uniqueDiffWithinAt hy
  rw [chartEvaluation_differential X d U z a θ hy]
  ext v
  change extDerivWithin (fun w => (f w).restrictScalars ℝ) S y v = extDerivWithin f S y v
  rw [extDerivWithin_apply hR.differentiableWithinAt hSR,
    extDerivWithin_apply hC.differentiableWithinAt hSC]
  apply Finset.sum_congr rfl
  intro i _
  have hi : DifferentiableWithinAt ℂ (fun w => f w (i.removeNth v)) S y :=
    ((analyticOnNhd_chartEvaluation_apply X d U z a θ (i.removeNth v)) y hy).differentiableAt.differentiableWithinAt
  change (-1 : ℤ) ^ i.val • fderivWithin ℝ (fun w => f w (i.removeNth v)) S y (v i) =
    (-1 : ℤ) ^ i.val • fderivWithin ℂ (fun w => f w (i.removeNth v)) S y (v i)
  rw [← DifferentiableWithinAt.restrictScalars_fderivWithin ℝ hi hSR] <;> rfl

end HodgeAtoms
