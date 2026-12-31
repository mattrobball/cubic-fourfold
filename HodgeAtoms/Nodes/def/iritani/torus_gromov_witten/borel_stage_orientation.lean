module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation
import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import TauCeti.Geometry.Manifold.PullbackGroupoid

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For every `s : ℕ`, the `s`-th finite Borel approximation of a point carries a compact
Hausdorff manifold structure of real dimension `2 * s` and a homological orientation satisfying
`BorelStageComplexOrientation`. -/
theorem exists_borelStageComplexOrientation (s : ℕ) :
    ∃ (hT2 : T2Space (borelApproximation PUnit.{1} s))
      (hCompact : CompactSpace (borelApproximation PUnit.{1} s))
      (hChart : ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit.{1} s))
      (o : @TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s) (Fin (2 * s) → ℝ)
        _ hT2 _ _ _ hChart (2 * s)),
      @BorelStageComplexOrientation s hT2 hCompact hChart o := by
  let e : ↥(borelApproximation PUnit.{1} s) ≃ₜ TauCeti.ComplexProjectiveSpace s :=
    (finiteModelProjectiveProjection_point_isHomeomorph s).homeomorph _
  let hT2 : T2Space (borelApproximation PUnit.{1} s) := e.isEmbedding.t2Space
  let hCompact : CompactSpace (borelApproximation PUnit.{1} s) :=
    ⟨by
      rw [← e.symm.range_eq_univ]
      exact isCompact_range e.symm.continuous⟩
  let hCP : ChartedSpace (Fin (2 * s) → ℝ) (TauCeti.ComplexProjectiveSpace s) :=
    complexChartRealCharts s (TauCeti.ComplexProjectiveSpace s)
  let hChart : ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit.{1} s) :=
    e.pullbackChartedSpace
  let oCP : TauCeti.HomologicalOrientation (TauCeti.ComplexProjectiveSpace s)
      (Fin (2 * s) → ℝ) (2 * s) :=
    complexChartTauOrientationData s (TauCeti.ComplexProjectiveSpace s)
  let o : TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s)
      (Fin (2 * s) → ℝ) (2 * s) :=
    oCP.comap e.isOpenEmbedding
  refine ⟨hT2, hCompact, hChart, o, ?_⟩
  rw [borelStageComplexOrientation_iff]
  intro y φ hφ hy
  have hp : finiteModelProjectiveProjection PUnit.{1} s = e.toContinuousMap := by
    ext x
    rfl
  have hfund : homologyMap ℤ (2 * s) (TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s))
      ((TauCeti.uliftIntHomologyIso (borelApproximation PUnit.{1} s) (2 * s)).hom
        (o.fundamentalClass (Module.finrank_fin_fun ℝ))) =
      (TauCeti.uliftIntHomologyIso (TopCat.of (TauCeti.ComplexProjectiveSpace s)) (2 * s)).hom
        (oCP.fundamentalClass (Module.finrank_fin_fun ℝ)) := by
    rw [hp]
    have hnat := ConcreteCategory.congr_hom
      (TauCeti.homologyMap_comp_uliftIntHomologyIso_hom
        (TopCat.ofHom e.toContinuousMap) (2 * s))
      (o.fundamentalClass (Module.finrank_fin_fun ℝ))
    refine hnat.symm.trans ?_
    exact congrArg (TauCeti.uliftIntHomologyIso (TopCat.of (TauCeti.ComplexProjectiveSpace s))
        (2 * s)).hom
      ((TauCeti.HomologicalOrientation.mapFundamentalClass_def o (Module.finrank_fin_fun ℝ)
        e.toContinuousMap).symm.trans
        (TauCeti.HomologicalOrientation.mapFundamentalClass_comap oCP (Module.finrank_fin_fun ℝ) e))
  rw [hfund]
  exact complexChartTauOrientationData_spec s (TauCeti.ComplexProjectiveSpace s) y φ hφ hy

end HodgeAtoms
