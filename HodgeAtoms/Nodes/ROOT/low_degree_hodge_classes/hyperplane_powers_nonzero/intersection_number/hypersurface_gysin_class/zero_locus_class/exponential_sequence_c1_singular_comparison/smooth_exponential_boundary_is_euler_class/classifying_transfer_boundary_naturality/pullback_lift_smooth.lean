module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic

public section

open Bundle
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- Smoothness of the lift of a smooth fibrewise isomorphism `E → f* K` to a map
`E → f* K` over the identity, on total spaces. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_boundary_naturality.pullback_lift_smooth"]
theorem classifyingTransferBoundaryNaturalityPullbackLiftSmooth
    (dMR dNR : ℕ) (M N : Type)
    [TopologicalSpace M] [ChartedSpace (Fin dMR → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [TopologicalSpace N] [ChartedSpace (Fin dNR → ℝ) N]
    [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (K : N → Type) [∀ y, AddCommGroup (K y)] [∀ y, Module ℂ (K y)]
    [∀ y, TopologicalSpace (K y)] [TopologicalSpace (TotalSpace ℂ K)]
    [FiberBundle ℂ K] [VectorBundle ℂ ℂ K] [VectorBundle ℝ ℂ K]
    [ContMDiffVectorBundle ∞ ℂ K 𝓘(ℝ, Fin dNR → ℝ)]
    (fSmooth : ContMDiffMap 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, Fin dNR → ℝ) M N ∞)
    (φ : ∀ x, E x ≃ₗ[ℂ] K (fSmooth x))
    (hφ : ContMDiff (𝓘(ℝ, Fin dMR → ℝ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, Fin dNR → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun z : TotalSpace ℂ E => (⟨fSmooth z.1, φ z.1 z.2⟩ : TotalSpace ℂ K))) :
    letI : ∀ x, Module ℝ ((fSmooth *ᵖ K) x) :=
      fun x => Module.complexToReal ((fSmooth *ᵖ K) x)
    letI : VectorBundle ℝ ℂ (fSmooth *ᵖ K) := VectorBundle.pullback ℝ fSmooth
    letI : ContMDiffVectorBundle ∞ ℂ (fSmooth *ᵖ K) 𝓘(ℝ, Fin dMR → ℝ) :=
      ContMDiffVectorBundle.pullback ℂ K 𝓘(ℝ, Fin dMR → ℝ) fSmooth
    ContMDiff (𝓘(ℝ, Fin dMR → ℝ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, Fin dMR → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun z : TotalSpace ℂ E => (⟨z.1, φ z.1 z.2⟩ : TotalSpace ℂ (fSmooth *ᵖ K))) := by
  letI : ∀ x, Module ℝ ((fSmooth *ᵖ K) x) :=
    fun x => Module.complexToReal ((fSmooth *ᵖ K) x)
  letI : VectorBundle ℝ ℂ (fSmooth *ᵖ K) := VectorBundle.pullback ℝ fSmooth
  letI : ContMDiffVectorBundle ∞ ℂ (fSmooth *ᵖ K) 𝓘(ℝ, Fin dMR → ℝ) :=
    ContMDiffVectorBundle.pullback ℂ K 𝓘(ℝ, Fin dMR → ℝ) fSmooth
  show ContMDiff (𝓘(ℝ, Fin dMR → ℝ).prod 𝓘(ℝ, ℂ))
    (𝓘(ℝ, Fin dMR → ℝ).prod 𝓘(ℝ, ℂ)) ∞
    (fun z : TotalSpace ℂ E => (⟨z.1, φ z.1 z.2⟩ : TotalSpace ℂ (fSmooth *ᵖ K)))
  intro z₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  constructor
  · exact Bundle.contMDiffAt_proj E
  · have h2 := (Bundle.contMDiffAt_totalSpace_iff.mp (hφ.contMDiffAt (x := z₀))).2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards with z
    have htriv : trivializationAt ℂ (fSmooth *ᵖ K) z₀.proj =
        (trivializationAt ℂ K (fSmooth z₀.proj)).pullback fSmooth :=
      FiberBundle.pullback_trivializationAt' fSmooth z₀.proj
    rw [htriv, Bundle.Trivialization.pullback_apply]
    rfl

end HodgeAtoms
