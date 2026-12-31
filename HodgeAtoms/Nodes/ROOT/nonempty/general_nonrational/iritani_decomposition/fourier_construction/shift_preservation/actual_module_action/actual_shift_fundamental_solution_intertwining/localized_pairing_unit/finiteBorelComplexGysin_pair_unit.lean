module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.finiteBorelComplexGysin_fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.pair_top_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.borelGlobalRes_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.api
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public noncomputable section
open CategoryTheory AlgebraicGeometry Manifold
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Integrating the restriction of a divisor Gysin class of ordinary top degree
against the unit gives the ordinary integral on the original divisor. -/
@[blueprint "HodgeAtoms.finiteBorelComplexGysin_pair_unit"]
theorem finiteBorelComplexGysin_pair_unit
    (D : Over (Spec (CommRingCat.of ℂ))) (Y : SmoothProjectiveComplexVariety)
    (d : ℕ) [SmoothOfRelativeDimension d D.hom] [IsProjective D.hom]
    [SmoothOfRelativeDimension (d + 1) Y.over.hom]
    [MulAction ℂˣ (ComplexPoint D)] [ContinuousSMul ℂˣ (ComplexPoint D)]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (hA : BorelStageComplexManifolds (ComplexPoint D) d)
    (hB : BorelStageComplexManifolds (ComplexPoint Y.over) (d + 1))
    (f : C(ComplexPoint D, ComplexPoint Y.over))
    (hf : ∀ (t : ℂˣ) x, f (t • x) = t • f x)
    (hfe : IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) ω f)
    (ha : ∀ (t : ℂˣ) (y : ComplexPoint D), t • y = y)
    (m : ℕ) (hm : m = d) [SmoothOfRelativeDimension m D.hom]
    (a : (TopCat.of (ComplexPoint D)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * m)) :
    letI := complexChartRealCharts m (ComplexPoint D)
    let x := DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint D)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * m) a
    ordinaryPoincarePairing Y (borelGlobalRes (ComplexPoint Y.over)
        (finiteBorelComplexGysin (R := ℂ) d (d + 1) (Nat.le_succ d) f hf hA hB
          (ordinaryToBorelCohomology (ComplexPoint D) ha x)))
        (borelGlobalRes (ComplexPoint Y.over) 1) =
      ordinaryComplexIntegral (ComplexPoint D) (2 * m) (complexChartTauOrientationData m (ComplexPoint D)) x := by
  subst m
  have pair (n : ℕ) (hn : TopologicalSpace.dim Y.over.left = n)
      [SmoothOfRelativeDimension n Y.over.hom]
      (b : (TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * n)) :
      letI := complexChartRealCharts n (ComplexPoint Y.over)
      let y := DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * n) b
      ordinaryPoincarePairing Y y 1 =
        ordinaryComplexIntegral (ComplexPoint Y.over) (2 * n)
          (complexChartTauOrientationData n (ComplexPoint Y.over)) y := by
    subst n
    exact ordinaryPoincarePairing_top_one_eq_complexIntegral Y b
  dsimp only
  rw [borelGlobalRes_unit, finiteBorelComplexGysin_fibre d _ _ hA hB f hf hfe ha a,
    pair (d + 1) (SmoothOfRelativeDimension.dim_eq Y.over.hom (d + 1))]
  letI := complexChartRealCharts d (ComplexPoint D)
  letI := complexChartRealCharts (d + 1) (ComplexPoint Y.over)
  exact ordinaryComplexIntegral_bettiOrientedGysinPushforward
    (complexChartTauOrientationData d (ComplexPoint D))
    (complexChartTauOrientationData (d + 1) (ComplexPoint Y.over)) (TopCat.ofHom f) a

end HodgeAtoms
