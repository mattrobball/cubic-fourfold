module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

@[expose] public section

open Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u v

/-- Every holomorphic maximal-atlas chart transports the native almost complex structure to
multiplication by `i` and its real differential commutes with every complex scalar. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent.native_chart_complex_structure"]
theorem HodgeAtoms.underlyingRealTangent_nativeChartComplexStructure
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (y : Y) (φ : OpenPartialHomeomorph Y E)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω Y) (hy : y ∈ φ.source) :
    letI : Module ℂ (TangentSpace 𝓘(ℝ, E) y) := inferInstanceAs (Module ℂ E)
    (∀ v : TangentSpace 𝓘(ℝ, E) y,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y).inverse
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ y)).symm
          (Complex.I • NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ y)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y v))) =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y y v) ∧
    (∀ (c : ℂ) (v : TangentSpace 𝓘(ℝ, E) y),
      NormedSpace.fromTangentSpace (φ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y (c • v)) =
        c • NormedSpace.fromTangentSpace (φ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y v)) := by
  classical
  letI : Module ℂ (TangentSpace 𝓘(ℝ, E) y) := inferInstanceAs (Module ℂ E)
  have hφ₁ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 Y :=
    IsManifold.maximalAtlas_subset_of_le (I := 𝓘(ℂ, E)) (m := 1) (n := ω) (by simp) hφ
  have hφR : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 Y :=
    IsManifold.maximalAtlas_subset_restrictScalars ℝ hφ₁
  have hd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) φ y :=
    mdifferentiableAt_of_mem_maximalAtlas hφ₁ hy
  have hlin (c : ℂ) (v : TangentSpace 𝓘(ℝ, E) y) :
      NormedSpace.fromTangentSpace (φ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y (c • v)) =
        c • NormedSpace.fromTangentSpace (φ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y v) := by
    let w : E := v
    have hcw := MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ hd (c • w)
    have hw := MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ hd w
    exact hcw.trans (((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) φ y).map_smul c w).trans
      (congrArg (fun z : E => c • z) hw.symm))
  have hinv (w : TangentSpace 𝓘(ℝ, E) y) :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y).inverse
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y w) = w := by
    have he : φ.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
      ⟨fun x hx => (mdifferentiableAt_of_mem_maximalAtlas hφR hx).mdifferentiableWithinAt,
        fun x hx => (mdifferentiableAt_symm_of_mem_maximalAtlas hφR hx).mdifferentiableWithinAt⟩
    have h := ContinuousLinearMap.inverse_equiv (he.mfderiv hy)
    change (↑(he.mfderiv hy) : _ →L[ℝ] _).inverse ((he.mfderiv hy) w) = w
    rw [h]
    exact (he.mfderiv hy).symm_apply_apply w
  refine ⟨?_, hlin⟩
  intro v
  have h : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ y)).symm
      (Complex.I • NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y v)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y (Complex.I • v) := by
    apply (NormedSpace.fromTangentSpace (φ y)).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact (hlin Complex.I v).symm
  rw [h]
  exact (hinv _).trans
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (M := Y) y (show E from v)).symm
