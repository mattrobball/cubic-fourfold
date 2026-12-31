module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Instances.Complex
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas

public section

open Bundle Filter Topology Classical
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- Smoothness of the frame-change coefficient of a fibrewise complex-linear isomorphism
between two complex line bundles: on the common base set of two smooth ℂ-linear
trivializations in the maximal fibrewise-linear atlas, the coordinate of `φ` applied to
the `e`-frame vector, measured by `k`, is smooth. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_boundary_naturality.smooth_frame_change"]
theorem classifyingTransferBoundaryNaturalitySmoothFrameChange
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (E K : M → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin d → ℝ)]
    [∀ x, AddCommGroup (K x)] [∀ x, Module ℂ (K x)] [∀ x, Module ℝ (K x)]
    [∀ x, TopologicalSpace (K x)] [TopologicalSpace (TotalSpace ℂ K)]
    [FiberBundle ℂ K] [VectorBundle ℂ ℂ K] [VectorBundle ℝ ℂ K]
    [ContMDiffVectorBundle ∞ ℂ K 𝓘(ℝ, Fin d → ℝ)]
    (e : Trivialization ℂ (Bundle.TotalSpace.proj : TotalSpace ℂ E → M))
    [e.IsLinear ℂ]
    (k : Trivialization ℂ (Bundle.TotalSpace.proj : TotalSpace ℂ K → M))
    [k.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M ℂ 𝓘(ℝ, Fin d → ℝ) ∞).maximalAtlas (TotalSpace ℂ E))
    (hk : k.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M ℂ 𝓘(ℝ, Fin d → ℝ) ∞).maximalAtlas (TotalSpace ℂ K))
    (φ : ∀ x, E x ≃ₗ[ℂ] K x)
    (hφ : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun z : TotalSpace ℂ E => (⟨z.1, φ z.1 z.2⟩ : TotalSpace ℂ K)))
    {x : M} (hx : x ∈ e.baseSet ∩ k.baseSet) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) ∞
      (fun y : M => if hy : y ∈ e.baseSet ∩ k.baseSet then
        k.linearEquivAt ℂ y hy.2 (φ y ((e.linearEquivAt ℂ y hy.1).symm 1)) else 0) x := by
  -- Frame section of E with e-coordinate constantly 1 on e.baseSet.
  let σE : ∀ y, E y := fun y => e.symm y 1
  have hxE : x ∈ e.baseSet := hx.1
  have hxK : x ∈ k.baseSet := hx.2
  -- Its e-coordinate is eventually the constant 1, hence smooth.
  have hσE_coord : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) ∞
      (fun y => (e (TotalSpace.mk' ℂ y (σE y))).2) x := by
    refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_const (c := (1 : ℂ))) ?_
    filter_upwards [e.open_baseSet.mem_nhds hxE] with y hy
    change (e (TotalSpace.mk' ℂ y (e.symm y 1))).2 = (1 : ℂ)
    have hsymm : e.symm y 1 = (e.linearEquivAt ℂ y hy).symm 1 :=
      (e.linearEquivAt_symm_apply (R := ℂ) y hy 1).symm
    rw [← e.linearEquivAt_apply (R := ℂ) y hy, hsymm, LinearEquiv.apply_symm_apply]
  have hs : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun y => TotalSpace.mk' ℂ y (σE y)) x :=
    (Bundle.Trivialization.contMDiffAt_section_iff_of_mem_maximalAtlas he hxE).mpr hσE_coord
  -- Compose with the smooth total-space map induced by φ.
  have ht : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun y => (⟨y, φ y (σE y)⟩ : TotalSpace ℂ K)) x := by
    have hφAt : ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) ∞
        (fun z : TotalSpace ℂ E => (⟨z.1, φ z.1 z.2⟩ : TotalSpace ℂ K))
        (TotalSpace.mk' ℂ x (σE x)) :=
      hφ.contMDiffAt
    -- φ_total ∘ section is definitionally the section with fibre φ(σE ·).
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) x hφAt hs
  have ht_mem : (⟨x, φ x (σE x)⟩ : TotalSpace ℂ K) ∈ k.source :=
    (k.mem_source (x := ⟨x, φ x (σE x)⟩)).2 hxK
  -- The k-coordinate of that composite is smooth.
  have hk_coord : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) ∞
      (fun y => (k (⟨y, φ y (σE y)⟩ : TotalSpace ℂ K)).2) x :=
    ((Bundle.Trivialization.contMDiffAt_iff_of_mem_maximalAtlas
        (f := fun y : M => (⟨y, φ y (σE y)⟩ : TotalSpace ℂ K)) hk ht_mem).mp ht).2
  -- Near x the stated coefficient agrees with that k-coordinate.
  refine hk_coord.congr_of_eventuallyEq ?_
  filter_upwards [IsOpen.mem_nhds (e.open_baseSet.inter k.open_baseSet) hx] with y hy
  have hyE : y ∈ e.baseSet := hy.1
  have hyK : y ∈ k.baseSet := hy.2
  have hy' : y ∈ e.baseSet ∩ k.baseSet := hy
  simp only [hy', ↓reduceDIte, σE]
  have hsymm : e.symm y 1 = (e.linearEquivAt ℂ y hyE).symm 1 :=
    (e.linearEquivAt_symm_apply (R := ℂ) y hyE 1).symm
  rw [← hsymm, k.linearEquivAt_apply (R := ℂ) y hyK]

end HodgeAtoms
