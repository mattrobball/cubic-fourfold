module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.borelStage_gysin_top
public import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.fibre_stability
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.api
public section

open CategoryTheory AlgebraicTopology.Singular Manifold
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- On an ordinary class of top degree, a divisor Gysin at the stable
Borel stage restricts to the ordinary oriented Gysin on the fibre. -/
@[blueprint "HodgeAtoms.finiteBorelComplexGysin_fibre"]
theorem finiteBorelComplexGysin_fibre
    (d : ℕ) (A B : Type)
    [TopologicalSpace A] [T2Space A] [CompactSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    [ChartedSpace (Fin d → ℂ) A] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω A]
    [ChartedSpace (Fin (d + 1) → ℂ) B] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω B]
    (hA : BorelStageComplexManifolds A d) (hB : BorelStageComplexManifolds B (d + 1))
    (f : C(A, B)) (hf : ∀ (t : ℂˣ) x, f (t • x) = t • f x)
    (hfe : IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) ω f)
    (ha : ∀ (t : ℂˣ) (y : A), t • y = y)
    (a : (TopCat.of A).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)) :
    letI := complexChartRealCharts d A
    letI := complexChartRealCharts (d + 1) B
    let x := DirectSum.of (fun k : ℕ => ((TopCat.of A).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * d) a
    borelGlobalRes B (finiteBorelComplexGysin (R := ℂ) d (d + 1) (Nat.le_succ d) f hf hA hB
        (ordinaryToBorelCohomology A ha x)) =
      DirectSum.of (fun k : ℕ => ((TopCat.of B).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * (d + 1))
        (bettiOrientedGysinPushforward ℂ (2 * d) (2 * (d + 1)) A B
          (complexChartTauOrientationData d A) (complexChartTauOrientationData (d + 1) B)
          (TopCat.ofHom f) (2 * d) (2 * (d + 1)) (by omega) a) := by
  let s := 2 * (d + 1)
  let b : borelCohomology (ModuleCat.of ℂ ℂ) A (2 * d) := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (finiteModelProjection A ha (2 * d)) (2 * d)).hom a
  let β := (borelStabilityEquiv (ModuleCat.of ℂ ℂ) A (2 * d) s (by omega)).symm b
  have ht := borelStage_gysin_top d (d + 1) A B hA hB f hf hfe s (by omega) β
  have hu := borelStabilityEquiv_ordinary_fibre A ha (2 * d) s (by omega) a
  rw [borelStageRes_apply] at hu
  unfold β b at ht
  rw [hu] at ht
  have hg := finiteBorelComplexGysin_apply_of_stage d f hf hA hB (2 * d) b s (by omega)
  erw [DirectSum.lof_eq_of ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) A k : Type)),
    DirectSum.lof_eq_of ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) B k : Type))] at hg
  dsimp only
  rw [ordinaryToBorelCohomology_apply_of]
  unfold b at hg
  erw [hg, borelGlobalRes_of, borelStageRes_apply]
  exact congrArg (DirectSum.of (fun k : ℕ => ((TopCat.of B).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) s) ht

end HodgeAtoms
