module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.complex_covector_bundle.complex_covector_bundle_native_atlas
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.complexified_cotangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.exterior_covectors

@[expose] public section

open Set
open scoped Manifold Bundle ContDiff ENat TensorProduct

universe uE uY

/-- The smooth complex bundle of alternating complex-valued forms on a complex manifold.

Its fibre at `y` is the space of continuous alternating real-multilinear maps from the real tangent
space at `y` to `ℂ`. The native alternating-map prebundle uses the tangent charts. Its transition
maps are smooth and complex-linear. Each fibre is naturally the `k`th exterior power of the complexified cotangent space and has complex rank `choose (2*n) k`.
-/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle"]
noncomputable def HodgeAtoms.complexFormBundle
    (n : ℕ) {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hn : Module.finrank ℂ E = n)
    (Y : Type uY) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (k : ℕ) :
    { a : VectorPrebundle ℝ (E [⋀^Fin k]→L[ℝ] ℂ)
        (fun y : Y ↦ TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℂ) //
      a.IsContMDiff 𝓘(ℝ, E) (⊤ : WithTop ℕ∞) ∧
        (∀ e ∈ a.pretrivializationAtlas, e.IsLinear ℂ) ∧
        (letI := a.totalSpaceTopology
         letI := a.toFiberBundle
         letI := a.toVectorBundle
         ContMDiffVectorBundle (⊤ : WithTop ℕ∞)
           (E [⋀^Fin k]→L[ℝ] ℂ)
           (fun y : Y ↦ TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℂ)
           𝓘(ℝ, E)) ∧
        ∀ y : Y,
          Nonempty (ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) ≃ₗ[ℂ]
            (TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℂ)) ∧
          Nonempty (⋀[ℂ]^k (TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℂ) ≃ₗ[ℂ]
            (TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℂ)) ∧
          Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℂ) = Nat.choose (2 * n) k } := by
  classical
  let tangent := HodgeAtoms.underlyingRealTangent n hn Y
  have hG : contDiffGroupoid ω 𝓘(ℂ, E) ≤ contDiffGroupoid ω 𝓘(ℝ, E) := by
    rw [StructureGroupoid.le_iff]
    intro e he
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at he ⊢
    obtain ⟨h1, h2⟩ := he
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      range_id, inter_univ, preimage_id_eq, Function.comp_id, Function.id_comp] at h1 h2 ⊢
    exact ⟨h1.restrict_scalars ℝ, h2.restrict_scalars ℝ⟩
  have hAnalyticReal : IsManifold 𝓘(ℝ, E) ω Y := by
    have : HasGroupoid Y (contDiffGroupoid ω 𝓘(ℝ, E)) :=
      hasGroupoid_of_le (G₁ := contDiffGroupoid ω 𝓘(ℂ, E)) inferInstance hG
    exact IsManifold.mk' _ _ _
  letI : IsManifold 𝓘(ℝ, E) ω Y := hAnalyticReal
  letI : IsManifold 𝓘(ℝ, E) ∞ Y := tangent.property.1
  let a := Bundle.ContinuousAlternatingMap.vectorPrebundle ℝ (Fin k)
    E (TangentSpace 𝓘(ℝ, E) : Y → Type _) ℂ (Bundle.Trivial Y ℂ)
  have hSmooth : a.IsContMDiff 𝓘(ℝ, E) (⊤ : WithTop ℕ∞) :=
    TauCeti.isContMDiff_continuousAlternatingMap_vectorPrebundle (by intro _; positivity)
  refine ⟨a, hSmooth, (HodgeAtoms.complexCovectorBundle_native_atlas (M := Y) 𝓘(ℝ, E) k).2, ?_, ?_⟩
  · let := a.totalSpaceTopology
    let := a.toFiberBundle
    let := a.toVectorBundle
    let := hSmooth
    exact a.contMDiffVectorBundle 𝓘(ℝ, E)
  · intro y
    let normedAddCommGroup : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) y) :=
      inferInstanceAs (NormedAddCommGroup E)
    let normedSpace : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) y) :=
      inferInstanceAs (NormedSpace ℝ E)
    let finiteDimensionalReal : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) y) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    have hy := tangent.property.2.2 y
    have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) = 2 * n := hy.2.2.1
    let dual := HodgeAtoms.complexifiedCotangent (TangentSpace 𝓘(ℝ, E) y)
    let finiteDimensionalComplex : FiniteDimensional ℂ
        (TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℂ) := dual.property.2.1
    let exterior := HodgeAtoms.exteriorCovectors
    let e := exterior.1 k (TangentSpace 𝓘(ℝ, E) y)
    refine ⟨⟨dual.1⟩, ⟨e⟩, ?_⟩
    calc
      Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℂ) =
          Module.finrank ℂ (⋀[ℂ]^k (TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℂ)) := e.finrank_eq.symm
      _ = (Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℂ)).choose k :=
        exteriorPower.finrank_eq ℂ (TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℂ) k
      _ = Nat.choose (2 * n) k := by
        calc
          _ = (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y)).choose k :=
            congrArg (fun d : ℕ => d.choose k) dual.property.2.2
          _ = Nat.choose (2 * n) k :=
            congrArg (fun d : ℕ => d.choose k) hdim
