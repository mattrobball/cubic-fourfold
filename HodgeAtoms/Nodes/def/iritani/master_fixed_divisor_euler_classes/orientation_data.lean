module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

/-- The Betti oriented Gysin pushforward along a map of compact complex
manifolds is the same for the sealed complex-chart orientations
(`complexChartTauOrientationData`, with `complexChartRealCharts`) as for the original complex
chart orientation witnesses (`complexChartTauOrientation` choices). -/
theorem bettiOrientedGysinPushforward_complexOrientationData_eq_choose {c : ℕ} {MD MW : Type}
    [TopologicalSpace MD] [T2Space MD] [CompactSpace MD]
    [ChartedSpace (Fin c → ℂ) MD] [IsManifold 𝓘(ℂ, Fin c → ℂ) ω MD]
    [TopologicalSpace MW] [T2Space MW] [CompactSpace MW]
    [ChartedSpace (Fin (c + 1) → ℂ) MW] [IsManifold 𝓘(ℂ, Fin (c + 1) → ℂ) ω MW]
    (f : TopCat.of MD ⟶ TopCat.of MW) (m t : ℕ) (hshift : m + 2 * (c + 1) = t + 2 * c)
    (a : (TopCat.of MD).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) :
    (letI := complexChartRealCharts c MD
     letI := complexChartRealCharts (c + 1) MW
     bettiOrientedGysinPushforward ℂ (2 * c) (2 * (c + 1)) MD MW
       (complexChartTauOrientationData c MD) (complexChartTauOrientationData (c + 1) MW)
       f m t hshift a) =
    (letI := (complexChartTauOrientation c MD).choose
     letI := (complexChartTauOrientation (c + 1) MW).choose
     bettiOrientedGysinPushforward ℂ (2 * c) (2 * (c + 1)) MD MW
       (complexChartTauOrientation c MD).choose_spec.choose
       (complexChartTauOrientation (c + 1) MW).choose_spec.choose
       f m t hshift a) := by
  have key : ∀ (RD : ChartedSpace (Fin (2 * c) → ℝ) MD)
      (RW : ChartedSpace (Fin (2 * (c + 1)) → ℝ) MW)
      (oD : TauCeti.HomologicalOrientation MD (Fin (2 * c) → ℝ) (2 * c))
      (oW : TauCeti.HomologicalOrientation MW (Fin (2 * (c + 1)) → ℝ) (2 * (c + 1))),
      RD = (complexChartTauOrientation c MD).choose →
      RW = (complexChartTauOrientation (c + 1) MW).choose →
      HEq oD (complexChartTauOrientation c MD).choose_spec.choose →
      HEq oW (complexChartTauOrientation (c + 1) MW).choose_spec.choose →
      (letI := RD
       letI := RW
       bettiOrientedGysinPushforward ℂ (2 * c) (2 * (c + 1)) MD MW oD oW
         f m t hshift a) =
      (letI := (complexChartTauOrientation c MD).choose
       letI := (complexChartTauOrientation (c + 1) MW).choose
       bettiOrientedGysinPushforward ℂ (2 * c) (2 * (c + 1)) MD MW
         (complexChartTauOrientation c MD).choose_spec.choose
         (complexChartTauOrientation (c + 1) MW).choose_spec.choose
         f m t hshift a) := by
    rintro RD RW oD oW rfl rfl hD hW
    obtain rfl := eq_of_heq hD
    obtain rfl := eq_of_heq hW
    rfl
  exact key _ _ _ _ (complexChartRealCharts_eq_choose c MD)
    (complexChartRealCharts_eq_choose (c + 1) MW)
    (complexChartTauOrientationData_heq_choose c MD)
    (complexChartTauOrientationData_heq_choose (c + 1) MW)

end HodgeAtoms
