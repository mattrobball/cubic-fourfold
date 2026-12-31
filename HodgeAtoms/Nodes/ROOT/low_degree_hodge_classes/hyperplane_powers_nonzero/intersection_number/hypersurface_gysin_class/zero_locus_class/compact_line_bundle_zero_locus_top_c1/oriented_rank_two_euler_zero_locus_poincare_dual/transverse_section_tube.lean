module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.transverse_section_tube_rank_two_smooth_linearization
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.transverse_section_tube_rank_two_smooth_normal_map

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A transverse section gives tubular coordinates from the Thom pair of its bundle
restricted to the zero set. On each fiber, the derivative at zero composed with the
section's intrinsic linearization recovers the inverse linear fiber trivialization. -/
@[blueprint "transverse_section_tube_rank_two"]
theorem transverseSectionTube_rankTwo
    {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, Fin n → ℝ)]
    (s : ContMDiffSection 𝓘(ℝ, Fin n → ℝ) F ∞ E)
    (Z : Set M)
    [ChartedSpace (Fin (n - 2) → ℝ) ↥Z]
    [IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) ∞ ↥Z]
    (i : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ↥Z M)
    (hi : ∀ z : ↥Z, i z = (z : M))
    (hZ : Z = {x : M | s x = 0}) :
    let N := (⇑i.toContinuousMap) *ᵖ E
    let ds := fun z : ↥Z => (TauCeti.sectionLinearization (F := F) 𝓘(ℝ, Fin n → ℝ)
          (fun x : M => x) (fun x : M => (s x : E x)) (i z)).toLinearMap
    (∀ z : ↥Z, Function.Surjective (ds z)) →
    (∀ z : ↥Z, i.isImmersion.tangentRange z (by simp) = LinearMap.ker (ds z)) →
    ∃ τ : TauCeti.thomPair F N ⟶ TopPair.ofSubset (Zᶜ : Set (TopCat.of M)),
      Topology.IsOpenEmbedding (TopPair.Hom.fst τ) ∧
      (∀ z : ↥Z, (TopPair.Hom.fst τ) (zeroSection F N z) = i z) ∧
      (∀ y : TotalSpace F N, (TopPair.Hom.fst τ) y ∈ Z ↔ y.2 = 0) ∧
      ∀ z : ↥Z, ∃ d : F →L[ℝ] (Fin n → ℝ),
        HasMFDerivAt (M := F) (M' := M) 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ)
          (fun v : F => (TopPair.Hom.fst τ (TotalSpace.mk' F z
            ((trivializationAt F N z).symmL ℝ z v)) : M)) 0 d ∧
        ∀ v : F, ds z (d v) = (trivializationAt F N z).symmL ℝ z v := by
  dsimp only
  intro hsurj hker
  let ds := fun z : ↥Z => (TauCeti.sectionLinearization (F := F)
    𝓘(ℝ, Fin n → ℝ) (fun x : M => x) (fun x : M => (s x : E x)) (i z)).toLinearMap
  have hzero : ∀ z : ↥Z, (s (i z) : E (i z)) = 0 := by
    intro z
    have hz : s (z : M) = 0 := by
      simpa [hZ] using z.property
    rw [hi z]
    exact hz
  have hds := transverseSectionTube_rankTwo_smoothLinearization
    (s := s) (Z := Z) (i := i) (hzero := hzero)
  exact transverseSectionTube_rankTwo_ofSmoothNormalMap hn Z i hi ds hds hsurj hker

end HodgeAtoms
