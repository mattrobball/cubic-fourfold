module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.Orientation.NormalOrientation
public import TauCeti.Topology.VectorBundle.Orientation.Basic
public import TauCeti.Topology.VectorBundle.Trivialization
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.normal_orientation_fiber
public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first

public section

open Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The preferred trivialization's mapped orientation, pushed along the normal-class
equivalence `m`, equals the reindexed intrinsic normal orientation (rank two). -/
theorem orientedTubeThomPoincareDual_absoluteDualClass_orient
    {n : ℕ} (hn : 2 ≤ n)
    (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin n → ℝ) M (Fin n))
    (Z : Set M)
    [ChartedSpace (Fin (n - 2) → ℝ) ↥Z]
    [IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) ∞ ↥Z]
    (i : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ↥Z M)
    (hninf : (∞ : ℕ∞ω) ≠ 0)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ F =
      Module.finrank ℝ (Fin n → ℝ) - Module.finrank ℝ (Fin (n - 2) → ℝ))
    (hF : Module.finrank ℝ F = 1 + 1)
    {N : ↥Z → Type} [∀ z, AddCommGroup (N z)] [∀ z, Module ℝ (N z)]
    [∀ z, FiniteDimensional ℝ (N z)]
    [∀ z, TopologicalSpace (N z)] [TopologicalSpace (TotalSpace F N)]
    [FiberBundle F N] [VectorBundle ℝ F N]
    (z : ↥Z)
    (hN : Module.finrank ℝ (N z) = 1 + 1)
    (q : TangentSpace 𝓘(ℝ, Fin n → ℝ) (i z) →ₗ[ℝ] N z)
    (hfInj : Function.Injective
      (mfderiv 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) i z).toLinearMap)
    (hExact : Function.Exact
      (mfderiv 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) i z).toLinearMap q)
    (hSurj : Function.Surjective q)
    (oSmoothZ : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (n - 2) → ℝ) ↥Z (Fin (n - 2)))
    (p : Orientation ℝ (N z) (Fin 2))
    (hNormalFirst : oSmoothZ.orientationAt z =
      kerOrientationQuotientFirst hfInj hExact hSurj
        (Orientation.reindex ℝ _ (finCongr (by omega : n = 2 + (n - 2)))
          (oSmoothM.orientationAt (i z)))
        p (Module.finrank_fin_fun ℝ) hN)
    (d : F →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) (i z))
    (hde : ∀ v : F, q (d v) =
      ((trivializationAt F N z).continuousLinearEquivAt ℝ z
        (FiberBundle.mem_baseSet_trivializationAt' z)).symm.toLinearEquiv v)
    (m : F ≃L[ℝ] i.isImmersion.NormalSpace z hninf)
    (hm : ∀ v : F, i.isImmersion.normalClassL z hninf (d v) = m v) :
    letI := i.normalSpaceFiberBundle hninf hdim
    letI := i.normalSpaceVectorBundle hninf hdim
    ((trivializationAt F N z).mapOrientation (Fin 2)
        (FiberBundle.mem_baseSet_trivializationAt' z) p).map (Fin 2) m.toLinearEquiv =
      (i.normalOrientation hninf hdim
        (oSmoothM.reindex (finCongr (by omega : n = (n - 2) + Module.finrank ℝ F)))
        oSmoothZ).reindex (finCongr hF) z := by
  let := i.normalSpaceFiberBundle hninf hdim
  let := i.normalSpaceVectorBundle hninf hdim
  have hb : z ∈ (trivializationAt F N z).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' z
  have hfiber :=
    orientedTubeThomPoincareDual_normalOrientation_fiber_rankTwo hn M oSmoothM Z i hF hninf
      hdim z hN q hfInj hExact hSurj oSmoothZ p hNormalFirst d
      (((trivializationAt F N z).continuousLinearEquivAt ℝ z hb).symm.toLinearEquiv)
      hde m hm
  -- mapOrientation = map linearEquivAt; join with m; identify with the fibre CLE form.
  have hlin :
      ((trivializationAt F N z).continuousLinearEquivAt ℝ z hb).toLinearEquiv =
        (trivializationAt F N z).linearEquivAt ℝ z hb :=
    Bundle.Trivialization.continuousLinearEquivAt_toLinearEquiv
      (e := trivializationAt F N z) (𝕜 := ℝ) (b := z) hb
  have hEq : (trivializationAt F N z).linearEquivAt ℝ z hb =
      (((trivializationAt F N z).continuousLinearEquivAt ℝ z hb).symm.toLinearEquiv).symm := by
    rw [← hlin]
    -- ↑e = (↑(e.symm)).symm via toLinearEquiv_symm on e.symm
    exact (ContinuousLinearEquiv.toLinearEquiv_symm
      ((trivializationAt F N z).continuousLinearEquivAt ℝ z hb).symm).symm
  rw [Bundle.Trivialization.mapOrientation_apply, ← Orientation.map_trans,
    TauCeti.VectorBundleOrientation.reindex_apply, hEq]
  exact hfiber

end HodgeAtoms
