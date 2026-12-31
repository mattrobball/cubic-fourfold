module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap

public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap

public section

open Bundle
open scoped Manifold ENat

universe uE uH uM

/-- Mathlib's alternating-map prebundle with constant complex coefficients has analytic
coordinate changes and its pretrivializations are complex linear on each fiber. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.complex_covector_bundle.complex_covector_bundle_native_atlas"]
theorem HodgeAtoms.complexCovectorBundle_native_atlas
    {E : Type uE} {H : Type uH} {M : Type uM}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : WithTop ℕ∞) M] (k : ℕ) :
    let a := Bundle.ContinuousAlternatingMap.vectorPrebundle ℝ (Fin k)
      E (TangentSpace I) ℂ (Bundle.Trivial M ℂ)
    a.IsContMDiff I (⊤ : WithTop ℕ∞) ∧
      ∀ e ∈ a.pretrivializationAtlas, e.IsLinear ℂ := by
  classical
  refine ⟨TauCeti.isContMDiff_continuousAlternatingMap_vectorPrebundle (by intro _; positivity), ?_⟩
  rintro _ ⟨e₁, e₂, he₁, he₂, rfl⟩
  exact
    { linear x hx :=
        { map_add := by
            intro f g
            ext v
            simp [Pretrivialization.continuousAlternatingMap,
              Pretrivialization.toFun']
          map_smul := by
            intro z f
            ext v
            have hx₂ : x ∈ e₂.baseSet := hx.2
            simp only [Pretrivialization.continuousAlternatingMap,
              Pretrivialization.toFun', ContinuousLinearMap.compContinuousAlternatingMap_coe,
              Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
              ContinuousAlternatingMap.smul_apply]
            rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₂ hx₂,
              Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₂ hx₂]
            exact (e₂.linear ℂ hx₂).map_smul z _ } }
