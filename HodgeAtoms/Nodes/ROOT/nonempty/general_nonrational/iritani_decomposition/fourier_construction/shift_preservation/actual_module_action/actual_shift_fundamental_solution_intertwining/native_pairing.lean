module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.complexify_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.complex_chart_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.complexify_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.ordinary_pullback_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.fixed_integral_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.pullback_mul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_end_geometry_setup

public noncomputable section
open CategoryTheory
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms
local notation "A" => HomogeneousParameterLocalization ℂ

/-- Compute a parity-twisted fixed-component trace using the complex chart presentation. -/
theorem seidelNativePairing_pullback (m : ℕ)
    {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
    [T2Space V] [T2Space W] [CompactSpace V] [CompactSpace W]
    [ChartedSpace (Fin m → ℂ) V] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω V]
    [MulAction ℂˣ V] [ContinuousSMul ℂˣ V] (fixed : ∀ (t : ℂˣ) (x : V), t • x = x)
    (h : V ≃ₜ W) :
    letI : ChartedSpace (Fin m → ℂ) W := h.chartedSpace
    ∀ [IsManifold 𝓘(ℂ, Fin m → ℂ) ω W],
    letI := complexChartRealCharts m W
    letI := complexChartRealCharts m V
    let sign : A ⊗[ℚ] OrdinaryCohomologyRing W ℚ →ₗ[A] A ⊗[ℚ] OrdinaryCohomologyRing W ℚ :=
      LinearMap.baseChange A (DirectSum.lmap (R := ℚ)
        (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
          (M := ((TopCat.of W).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) q : Type))))
    let native (x : A ⊗[ℚ] OrdinaryCohomologyRing W ℚ) :=
      complexifyFixedBorelCoefficients V fixed
        ((ordinaryCohomologyPullback ℚ h.toContinuousMap).toLinearMap.baseChange A x)
    ∀ (n : ℕ) (u s v : A ⊗[ℚ] OrdinaryCohomologyRing W ℚ),
    localizedFixedBorelIntegral W (2 * m) (complexChartTauOrientationData m W)
      (sign^[n] u * s * v) =
    localizedComplexBorelIntegral V (2 * m) (complexChartTauOrientationData m V) fixed
      ((localizedBorelLoopParity V)^[n] (native u) * native s * native v) := by
  let : ChartedSpace (Fin m → ℂ) W := h.chartedSpace
  intro manifold sign native n u s v
  let := complexChartRealCharts m W
  let := complexChartRealCharts m V
  let hd : Diffeomorph 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) V W ω :=
    { toEquiv := h.toEquiv
      contMDiff_toFun := contMDiff_homeomorph_chartedSpace h
      contMDiff_invFun := contMDiff_homeomorph_symm_chartedSpace h }
  have hp : native (sign^[n] u) = (localizedBorelLoopParity V)^[n] (native u) := by
    clear s v
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      unfold native sign
      rw [ordinaryCohomologyPullback_parity, complexifyFixedBorelCoefficients_parity]
  rw [← localizedFixedBorelIntegral_pullback (2 * m) V W
    (complexChartTauOrientationData m V) (complexChartTauOrientationData m W)
    h.toContinuousMap (complexChartFundamentalClass_diffeomorph m hd),
    ← localizedComplexBorelIntegral_complexify V _ _ fixed,
    ordinaryCohomologyPullback_baseChange_mul, ordinaryCohomologyPullback_baseChange_mul,
    complexifyFixedBorelCoefficients_mul, complexifyFixedBorelCoefficients_mul, ← hp]

end HodgeAtoms
