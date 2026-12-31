module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.Orientation.EulerClass

public section

open Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

@[blueprint "transverse_section_tube_rank_two_smooth_linearization"]
theorem transverseSectionTube_rankTwo_smoothLinearization
    {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, Fin n → ℝ)]
    (s : ContMDiffSection 𝓘(ℝ, Fin n → ℝ) F ∞ E)
    (Z : Set M)
    [ChartedSpace (Fin (n - 2) → ℝ) ↥Z]
    [IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) ∞ ↥Z]
    (i : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - 2) → ℝ)
      𝓘(ℝ, Fin n → ℝ) ∞ ↥Z M)
    (hzero : ∀ z : ↥Z, (s (i z) : E (i z)) = 0) :
    let N := (⇑i.toContinuousMap) *ᵖ E
    let ds := fun z : ↥Z => (TauCeti.sectionLinearization (F := F)
      𝓘(ℝ, Fin n → ℝ) (fun x : M => x) (fun x : M => (s x : E x)) (i z)).toLinearMap
    let I := 𝓘(ℝ, Fin (n - 2) → ℝ)
    ContMDiff
      (I.prod 𝓘(ℝ, Fin n → ℝ)) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace (Fin n → ℝ)
          ((⇑i.toContinuousMap) *ᵖ
            (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)) =>
        TotalSpace.mk' F (E := N) p.proj (ds p.proj p.snd)) := by
  have hg : ContMDiff 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
      ⇑i.toContinuousMap := i.contMDiff
  have hs : ContMDiff 𝓘(ℝ, Fin n → ℝ)
      (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, F)) ∞
      fun x : M => TotalSpace.mk' F x (s x : E x) := s.contMDiff
  have hlift := SymplecticGeometry.contMDiff_sectionLinearization_pullback
    (k := ∞) (m := ∞) (by simp) hs i.toContinuousMap hg hzero
  refine (Bundle.Pullback.contMDiff_iff i.toContinuousMap hg).mpr ⟨?_, ?_⟩
  · exact contMDiff_proj _
  · exact hlift

end HodgeAtoms
