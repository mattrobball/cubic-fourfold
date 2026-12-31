module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.orientation_congr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public noncomputable section
open CategoryTheory
open scoped Manifold ContDiff
namespace HodgeAtoms
/-- Sealed complex orientations give the same equivariant Gysin map as the original chart witnesses. -/
theorem equivariantComplexGysinPushforward_complexOrientation_compat {D W : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W] (k n : ℕ)
    [T2Space (borelApproximation D (k + 2))] [CompactSpace (borelApproximation D (k + 2))]
    [T2Space (borelApproximation W (k + 2))] [CompactSpace (borelApproximation W (k + 2))]
    [ChartedSpace (Fin n → ℂ) (borelApproximation D (k + 2))]
    [ChartedSpace (Fin (n + 1) → ℂ) (borelApproximation W (k + 2))]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω (borelApproximation D (k + 2))]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω (borelApproximation W (k + 2))]
    (j : C(D, W)) (hj : ∀ (t : ℂˣ) (x : D), j (t • x) = t • j x) :
    let d := (fun {a b : ChartedSpace (Fin (2 * n) → ℝ) (borelApproximation D (k + 2))} (_ : a = b) => b)
      (complexChartRealCharts_eq_choose n (borelApproximation D (k + 2)))
    let w := (fun {a b : ChartedSpace (Fin (2 * (n + 1)) → ℝ) (borelApproximation W (k + 2))} (_ : a = b) => b)
      (complexChartRealCharts_eq_choose (n + 1) (borelApproximation W (k + 2)))
    let od := (fun {α β : Type} {a : α} {b : β} (_ : HEq a b) => b)
      (complexChartTauOrientationData_heq_choose n (borelApproximation D (k + 2)))
    let ow := (fun {α β : Type} {a : α} {b : β} (_ : HEq a b) => b)
      (complexChartTauOrientationData_heq_choose (n + 1) (borelApproximation W (k + 2)))
    (letI := d; letI := w;
      equivariantComplexGysinPushforward k n od ow j hj
        (finiteBorelCohomologyStability D k (k + 2) k (by omega) (by omega))) =
    (letI := complexChartRealCharts n (borelApproximation D (k + 2));
      letI := complexChartRealCharts (n + 1) (borelApproximation W (k + 2));
      equivariantComplexGysinPushforward k n
        (complexChartTauOrientationData n (borelApproximation D (k + 2)))
        (complexChartTauOrientationData (n + 1) (borelApproximation W (k + 2))) j hj
        (finiteBorelCohomologyStability D k (k + 2) k (by omega) (by omega))) := by
  dsimp only
  apply equivariantComplexGysinPushforward_congr_orientation
  · exact (complexChartRealCharts_eq_choose n (borelApproximation D (k + 2))).symm
  · exact (complexChartRealCharts_eq_choose (n + 1) (borelApproximation W (k + 2))).symm
  · exact (complexChartTauOrientationData_heq_choose n (borelApproximation D (k + 2))).symm
  · exact (complexChartTauOrientationData_heq_choose (n + 1) (borelApproximation W (k + 2))).symm
end HodgeAtoms
