module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Manifold.Submanifold.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Hironaka.Manifold.Submanifold.Manifold
import Hironaka.Manifold.Submanifold.Restrict
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.RestrictScalars
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction_public.NeighborhoodDeformationRetractionData

public section

open scoped ContDiff Manifold Classical
open Set Manifold

namespace HodgeAtoms

/-- The inclusion of a closed complex submanifold is a holomorphic embedding: it is a
topological embedding, and in adapted charts it has a holomorphic local left inverse, hence
is an immersion. -/
private theorem isSmoothEmbedding_subtypeVal_closedSubmanifold
    {M : Type*} {n c : ℕ} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) M]
    {S : Set M}
    (hS : IsClosedSubmanifold (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) S c) :
    letI := hS.chartedSpace
    haveI := hS.isManifold'
    IsSmoothEmbedding (modelWithCornersSelf ℂ (Fin (n - c) → ℂ))
      (modelWithCornersSelf ℂ (Fin n → ℂ)) ω (Subtype.val : S → M) := by
  let _inst := hS.chartedSpace
  have _hMan := hS.isManifold'
  refine ⟨?immersion, Topology.IsEmbedding.subtypeVal⟩
  have hf : ContMDiff 𝓘(ℂ, Fin (n - c) → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (Subtype.val : S → M) :=
    hS.contMDiff_val
  have hn : (1 : ℕ∞ω) ≤ ω := le_top
  refine TauCeti.isImmersion_iff_forall_isImmersionAt.mpr fun a => ?_
  let φ := hS.adaptedChartAt a
  let σ := hS.adaptedIdx a
  have hφ : IsAdaptedChart (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) S φ σ :=
    hS.isAdaptedChart_adaptedChartAt a
  have haφ : (a : M) ∈ φ.source := hS.mem_source_adaptedChartAt a
  let U₀ : Set M := φ.source ∩ φ ⁻¹' {y | embedCompl σ (projCompl σ y) ∈ φ.target}
  have hU₀ : IsOpen U₀ :=
    φ.isOpen_inter_preimage
      (φ.open_target.preimage ((continuous_embedCompl σ).comp (continuous_projCompl σ)))
  have haU₀ : (a : M) ∈ U₀ := by
    refine ⟨haφ, ?_⟩
    simpa using hφ.mem_target_of_mem_source haφ
  let g : M → S := fun z =>
    if hz : z ∈ U₀ then (hφ.chartOn a.2).symm (projCompl σ (φ z)) else a
  have hgU₀ : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n - c) → ℂ) ω g U₀ := by
    have hφdiff : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω φ φ.source :=
      contMDiffOn_of_mem_maximalAtlas (n := ω) hφ.1
    have hproj : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n - c) → ℂ) ω (projCompl σ) :=
      (contMDiff_iff_contDiff.mpr (contDiff_projCompl σ))
    have hsymm : ContMDiffOn 𝓘(ℂ, Fin (n - c) → ℂ) 𝓘(ℂ, Fin (n - c) → ℂ) ω
        (hφ.chartOn a.2).symm (hφ.chartOn a.2).target :=
      contMDiffOn_symm_of_mem_maximalAtlas (n := ω) (hφ.chartOn_mem_maximalAtlas' hS a.2)
    have hmid : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n - c) → ℂ) ω
        (projCompl σ ∘ φ) U₀ :=
      hproj.comp_contMDiffOn (hφdiff.mono fun z hz => hz.1)
    have hcomp : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n - c) → ℂ) ω
        ((hφ.chartOn a.2).symm ∘ projCompl σ ∘ φ) U₀ :=
      hsymm.comp hmid fun z hz => by
        simpa [IsAdaptedChart.chartOn_target] using hz.2
    exact hcomp.congr fun z hz => by
      change g z = (hφ.chartOn a.2).symm (projCompl σ (φ z))
      simp only [g, hz, dite_eq_left]
  have hg : MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n - c) → ℂ) g (a : M) :=
    (hgU₀.contMDiffAt (hU₀.mem_nhds haU₀)).mdifferentiableAt (by simp)
  have hgf : (g ∘ (Subtype.val : S → M)) =ᶠ[nhds a] id := by
    have : {y : S | (y : M) ∈ U₀} ∈ nhds a :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (hU₀.mem_nhds haU₀)
    filter_upwards [this] with y hy
    change g y = y
    simp only [g, hy, ↓reduceDIte]
    exact (hφ.chartOn a.2).left_inv (show (y : M) ∈ φ.source from hy.1)
  exact hf.contMDiffOn.isImmersionAt_of_comp_eventuallyEq_id isOpen_univ (mem_univ a) hn hg hgf

/-- A closed complex submanifold has a strong deformation retraction of a
neighborhood, fixing the subspace. -/
@[blueprint "closed_complex_submanifold_neighborhood_retraction"]
theorem closed_complex_submanifold_neighborhood_retraction
    {M : Type*} {n c : ℕ} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) M]
    [T2Space M] [SecondCountableTopology M]
    {S : Set M}
    (hS : Manifold.IsClosedSubmanifold
      (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) S c) :
    Nonempty (NeighborhoodDeformationRetractionData M S) := by
  let _inst := hS.chartedSpace
  have _hMan := hS.isManifold'
  have : IsManifold 𝓘(ℝ, Fin (n - c) → ℂ) ω S :=
    TauCeti.ComplexManifold.isManifold_real (E := Fin (n - c) → ℂ) (n := ω) (X := S)
  have : IsManifold 𝓘(ℝ, Fin n → ℂ) ω M :=
    TauCeti.ComplexManifold.isManifold_real (E := Fin n → ℂ) (n := ω) (X := M)
  have : IsManifold 𝓘(ℝ, Fin (n - c) → ℂ) ∞ S := IsManifold.of_le le_top
  have : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ M := IsManifold.of_le le_top
  have hEmbω := isSmoothEmbedding_subtypeVal_closedSubmanifold hS
  have hEmbRω : IsSmoothEmbedding 𝓘(ℝ, Fin (n - c) → ℂ) 𝓘(ℝ, Fin n → ℂ) ω
      (Subtype.val : S → M) :=
    hEmbω.restrictScalars ℝ (by simp)
  have hEmb : IsSmoothEmbedding 𝓘(ℝ, Fin (n - c) → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (Subtype.val : S → M) := by
    refine ⟨?_, hEmbRω.isEmbedding⟩
    have hf : ContMDiff 𝓘(ℝ, Fin (n - c) → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (Subtype.val : S → M) :=
      hEmbRω.contMDiff.of_le le_top
    exact hf.isImmersion_of_injective_mfderiv (by simp) fun x =>
      (hEmbRω.isImmersion.mfderiv_injective (by simp) x)
  let f : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - c) → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ S M :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Subtype.val : S → M) hEmb
  have hdeformation : Nonempty (NeighborhoodDeformationRetractionData M (range (f : S → M))) := by
    obtain ⟨U, hUopen, _, hfU, rU, hrU, hHU⟩ :=
      f.exists_deformation_subset isOpen_univ (subset_univ _)
    refine ⟨⟨U, hUopen, hfU, ContinuousMap.inclusion hfU, ?_, rU, hrU, ?_⟩⟩
    · intro x
      rfl
    · exact Classical.choice hHU
  simpa [f, TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding] using hdeformation

end HodgeAtoms
