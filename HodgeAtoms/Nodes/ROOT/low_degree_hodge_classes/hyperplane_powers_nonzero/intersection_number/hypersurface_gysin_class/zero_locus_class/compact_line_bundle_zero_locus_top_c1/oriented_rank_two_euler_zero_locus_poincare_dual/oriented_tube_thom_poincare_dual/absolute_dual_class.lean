module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Basic
public import SymplecticGeometry.Geometry.Manifold.Orientation.NormalOrientation
public import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.Normalized
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.LinearAlgebra.Orientation.Exact.Basic
public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.slice_absolute
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.normal_orientation_fiber
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.normal_equiv
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.absolute_dual_class_fiber_pull
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.absolute_dual_class_rel_pull
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.absolute_dual_class_orient

public section

open Bundle CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "ℤₗ" => ModuleCat.of ℤ (ULift ℤ)

/-- **Matching test pullbacks at one point.** At a point `z` of `Z`, the fibre test map
`g = τ ∘ (inverse preferred trivialization at z)` pulls the class `a` on `(M, M \ Z)`
(restricting via `τ` to the oriented Thom class of `N`) and the relative dual class of `i`
on `(M, M \ range i)` for a normal orientation `o` to the same class, provided the
derivative `d` of `g` at `0` realizes the normal-space equivalence `m` and `m` carries the
mapped fibre orientation of `N` at `z` to `o z`. -/
private theorem orientedTubeThomPoincareDual_absoluteDualClass_testPull
    {n : ℕ} (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    (Z : Set M)
    [ChartedSpace (Fin (n - 2) → ℝ) ↥Z]
    [IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) ∞ ↥Z]
    (i : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ↥Z M)
    (hninf : (∞ : ℕ∞ω) ≠ 0)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ F =
      Module.finrank ℝ (Fin n → ℝ) - Module.finrank ℝ (Fin (n - 2) → ℝ))
    (hf : IsClosed (Set.range ⇑i))
    {W : TopologicalSpace.Opens M}
    {Φ : letI := i.normalSpaceFiberBundle hninf hdim
      TotalSpace F (fun x ↦ i.isImmersion.NormalSpace x hninf) ≃ₘ^∞⟮
        𝓘(ℝ, Fin (n - 2) → ℝ).prod 𝓘(ℝ, F), 𝓘(ℝ, Fin n → ℝ)⟯ W}
    (hΦ : i.IsNormalizedTube hninf hdim Φ)
    (hF : Module.finrank ℝ F = 1 + 1)
    (o : letI := i.normalSpaceFiberBundle hninf hdim
      letI := i.normalSpaceVectorBundle hninf hdim
      TauCeti.VectorBundleOrientation F (fun x ↦ i.isImmersion.NormalSpace x hninf)
        (Fin (1 + 1)))
    {N : ↥Z → Type} [∀ z, AddCommGroup (N z)] [∀ z, Module ℝ (N z)]
    [∀ z, TopologicalSpace (N z)] [TopologicalSpace (TotalSpace F N)]
    [FiberBundle F N] [VectorBundle ℝ F N]
    (oN : TauCeti.VectorBundleOrientation F N (Fin 2))
    (τ : TauCeti.thomPair F N ⟶ TopPair.ofSubset (Zᶜ : Set (TopCat.of M)))
    (a : (TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularCohomology ℤₗ ℤ ℤₗ 2)
    (ha : TopPair.singularCohomologyMap (R := ℤₗ) (k := ℤ) (M := ℤₗ) τ 2 a =
      oN.thomClass hF)
    (z : ↥Z) (hb : z ∈ (trivializationAt F N z).baseSet)
    (g : F → M)
    (hgdef : g = fun v : F => ((TopPair.Hom.fst τ)
        (TotalSpace.mk' F z ((trivializationAt F N z).symmL ℝ z v)) : M))
    (hg : Continuous g) (hg0 : g 0 = i z)
    (hgZ : ∀ v : F, g v ∈ Z → v = 0)
    (hgf : ∀ v : F, g v ∈ Set.range ⇑i → v = 0)
    (d : F →L[ℝ] (Fin n → ℝ)) (hd : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ) g 0 d)
    (m : F ≃L[ℝ] i.isImmersion.NormalSpace z hninf)
    (hm : ∀ v : F, i.isImmersion.normalClassL z hninf (d v) = m v)
    (horient : ((trivializationAt F N z).mapOrientation (Fin 2) hb (oN z)).map (Fin 2)
        m.toLinearEquiv = o z) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of F) (Y := TopCat.of M)
          (TopCat.ofHom ⟨g, hg⟩) (B := {0}ᶜ) (B' := Zᶜ)
          (fun v hv h ↦ (Set.mem_compl_singleton_iff.1 hv) (hgZ v h))) 2 a =
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of F) (Y := TopCat.of M)
          (TopCat.ofHom ⟨g, hg⟩) (B := {0}ᶜ) (B' := (Set.range ⇑i)ᶜ)
          (fun v hv h ↦ (Set.mem_compl_singleton_iff.1 hv) (hgf v h))) 2
        (i.relDualClass hninf hdim hf o hF) := by
  subst hgdef
  exact (orientedTubeThomPoincareDual_absoluteDualClass_fiberPull oN hF τ a ha z hb hg
      (fun v hv h ↦ (Set.mem_compl_singleton_iff.1 hv) (hgZ v h))).trans
    (orientedTubeThomPoincareDual_absoluteDualClass_relPull i hninf hdim hf hΦ o hF z
      _ hF m horient _ hg hg0 hgf d hd hm).symm

/-- **Absolute comparison from matching tests.** With `range i = Z`, fibre test maps
`g z` at every point (continuous, `g z 0 = i z`, meeting `Z` only at `0`) whose
derivatives at `0` realize normal-space equivalences, if the class `a` on `(M, M \ Z)` and
the relative dual class of `i` for a rank-two normal orientation `o` have equal pullbacks
along every test map, then the absolute image of `a` is the dual class of `i` for `o`. -/
private theorem orientedTubeThomPoincareDual_absoluteDualClass_ofTests
    {n : ℕ} (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    (Z : Set M)
    [ChartedSpace (Fin (n - 2) → ℝ) ↥Z]
    [IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) ∞ ↥Z]
    (i : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ↥Z M)
    (hninf : (∞ : ℕ∞ω) ≠ 0)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ F =
      Module.finrank ℝ (Fin n → ℝ) - Module.finrank ℝ (Fin (n - 2) → ℝ))
    (hf : IsClosed (Set.range ⇑i))
    (hrange : Set.range ⇑i = Z)
    (hF : Module.finrank ℝ F = 1 + 1)
    (o : letI := i.normalSpaceFiberBundle hninf hdim
      letI := i.normalSpaceVectorBundle hninf hdim
      TauCeti.VectorBundleOrientation F (fun x ↦ i.isImmersion.NormalSpace x hninf)
        (Fin (1 + 1)))
    (a : (TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularCohomology ℤₗ ℤ ℤₗ 2)
    (g : ↥Z → F → M) (hg : ∀ z, Continuous (g z)) (hg0 : ∀ z, g z 0 = i z)
    (hgZ : ∀ z v, g z v ∈ Z → v = 0)
    (hgf : ∀ z v, g z v ∈ Set.range ⇑i → v = 0)
    (d : ↥Z → F →L[ℝ] (Fin n → ℝ))
    (hd : ∀ z, HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ) (g z) 0 (d z))
    (m : ∀ z, F ≃L[ℝ] i.isImmersion.NormalSpace z hninf)
    (hm : ∀ z v, i.isImmersion.normalClassL z hninf (d z v) = m z v)
    (hpull : ∀ z,
      TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (X := TopCat.of F) (Y := TopCat.of M)
            (TopCat.ofHom ⟨g z, hg z⟩) (B := {0}ᶜ) (B' := Zᶜ)
            (fun v hv h ↦ (Set.mem_compl_singleton_iff.1 hv) (hgZ z v h))) 2 a =
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (X := TopCat.of F) (Y := TopCat.of M)
            (TopCat.ofHom ⟨g z, hg z⟩) (B := {0}ᶜ) (B' := (Set.range ⇑i)ᶜ)
            (fun v hv h ↦ (Set.mem_compl_singleton_iff.1 hv) (hgf z v h))) 2
          (i.relDualClass hninf hdim hf o hF)) :
    (TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularCohomologyπ ℤₗ ℤ ℤₗ 2 a =
      letI := i.normalSpaceFiberBundle hninf hdim
      letI := i.normalSpaceVectorBundle hninf hdim
      i.dualClass hninf hdim hf o hF := by
  -- Align the two integral linear structures before specializing to the two classes.
  have hslice := orientedTubeThomPoincareDual_sliceAbsolute_eq (P := F) (Q := F) (R := ℤₗ) (k := ℤ)
      (M := ℤₗ) i hninf hdim hf g hg hg0 hgf d hd m hm (S := Z) hrange.symm (r := 2)
      hF.symm
  have hlin : (ModuleCat.instLinear : Linear ℤ (ModuleCat.{0} ℤ)) =
      Linear.preadditiveIntLinear := Subsingleton.elim _ _
  rw [hlin] at hslice
  exact (hslice a (i.relDualClass hninf hdim hf o hF) hpull).trans
    (TauCeti.SmoothEmbedding.dualClass_eq_singularCohomologyπ_relDualClass
      i hninf hdim hf o hF).symm

/-- **The absolute image is the intrinsic dual class, rank two.** In the
setting of `oriented_tube_thom_poincare_dual_rank_two` (without the homological
orientation of `Z` or any Poincaré duality), the absolute image of a relative class
`a` restricting via `τ` to the oriented Thom class of `N` equals the intrinsic dual
class of `i` for its induced normal orientation reindexed to `Fin 2`, exactly as in
`orientedTubeThomPoincareDual_dualCap_rankTwo` with `P = F`. -/
@[blueprint "oriented_tube_thom_poincare_dual_absolute_dual_class"]
theorem orientedTubeThomPoincareDual_absoluteDualClass_rankTwo
    {n : ℕ} (hn : 2 ≤ n)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin n → ℝ) M (Fin n))
    (Z : Set M)
    [ChartedSpace (Fin (n - 2) → ℝ) ↥Z]
    [IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) ∞ ↥Z]
    (i : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ↥Z M)
    [CompactSpace ↥Z]
    (hi : ∀ z : ↥Z, i z = (z : M))
    (hninf : (∞ : ℕ∞ω) ≠ 0)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ F =
      Module.finrank ℝ (Fin n → ℝ) - Module.finrank ℝ (Fin (n - 2) → ℝ))
    (hf : IsClosed (Set.range ⇑i))
    {N : ↥Z → Type} [∀ z, AddCommGroup (N z)] [∀ z, Module ℝ (N z)]
    [∀ z, FiniteDimensional ℝ (N z)]
    [∀ z, TopologicalSpace (N z)] [TopologicalSpace (TotalSpace F N)]
    [FiberBundle F N] [VectorBundle ℝ F N]
    (oN : TauCeti.VectorBundleOrientation F N (Fin 2))
    (hF : Module.finrank ℝ F = 1 + 1)
    (hN : ∀ z : ↥Z, Module.finrank ℝ (N z) = 1 + 1)
    (τ : TauCeti.thomPair F N ⟶ TopPair.ofSubset (Zᶜ : Set (TopCat.of M)))
    (hOpen : Topology.IsOpenEmbedding (TopPair.Hom.fst τ))
    (hZero : ∀ z : ↥Z, (TopPair.Hom.fst τ) (zeroSection F N z) = i z)
    (hSupport : ∀ y : TotalSpace F N, (TopPair.Hom.fst τ) y ∈ Z ↔ y.2 = 0)
    (q : ∀ z : ↥Z, TangentSpace 𝓘(ℝ, Fin n → ℝ) (i z) →ₗ[ℝ] N z)
    (hDeriv : ∀ z : ↥Z, ∃ d : F →L[ℝ] (Fin n → ℝ),
        HasMFDerivAt (M := F) (M' := M) 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ)
          (fun v : F => (TopPair.Hom.fst τ (TotalSpace.mk' F z
            ((trivializationAt F N z).symmL ℝ z v)) : M)) 0 d ∧
        ∀ v : F, q z (d v) = (trivializationAt F N z).symmL ℝ z v)
    (hExact : ∀ z : ↥Z,
      Function.Exact
        (mfderiv 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) i z).toLinearMap (q z))
    (hSurj : ∀ z : ↥Z, Function.Surjective (q z))
    (oSmoothZ : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (n - 2) → ℝ) ↥Z (Fin (n - 2)))
    (hNormalFirst : ∀ z : ↥Z,
      have hi' : Function.Injective
          (mfderiv 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) i z).toLinearMap :=
        (i.isImmersion.isDiffImmersionAt (by simp) z).mfderiv_injective
      oSmoothZ.orientationAt z =
        kerOrientationQuotientFirst hi' (hExact z) (hSurj z)
          (Orientation.reindex ℝ _ (finCongr (by omega : n = 2 + (n - 2)))
            (oSmoothM.orientationAt (i z)))
          (oN z) (Module.finrank_fin_fun ℝ) (hN z))
    (a : (TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularCohomology ℤₗ ℤ ℤₗ 2)
    (ha : TopPair.singularCohomologyMap (R := ℤₗ) (k := ℤ) (M := ℤₗ) τ 2 a =
      oN.thomClass hF) :
    (TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularCohomologyπ ℤₗ ℤ ℤₗ 2 a =
      letI := i.normalSpaceFiberBundle hninf hdim
      letI := i.normalSpaceVectorBundle hninf hdim
      i.dualClass hninf hdim hf
        ((i.normalOrientation hninf hdim
          (oSmoothM.reindex (finCongr (by omega : n = (n - 2) + Module.finrank ℝ F)))
          oSmoothZ).reindex (finCongr hF)) hF := by
  let := i.normalSpaceFiberBundle hninf hdim
  let := i.normalSpaceVectorBundle hninf hdim
  have hrange : Set.range ⇑i = Z := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      rw [hi z]
      exact z.property
    · intro hy
      exact ⟨⟨y, hy⟩, by rw [hi]⟩
  have hbmem : ∀ z : ↥Z, z ∈ (trivializationAt F N z).baseSet :=
    fun z => FiberBundle.mem_baseSet_trivializationAt' z
  have hker : ∀ z : ↥Z, LinearMap.ker (q z) = i.isImmersion.tangentRange z hninf := by
    intro z
    rw [Manifold.IsImmersion.tangentRange_def]
    exact LinearMap.exact_iff.mp (hExact z)
  have hsymm : ∀ (z : ↥Z) (v : F),
      (trivializationAt F N z).symmL ℝ z v =
        ((trivializationAt F N z).continuousLinearEquivAt ℝ z (hbmem z)).symm v := by
    intro z v
    have hEq : (trivializationAt F N z).symmL ℝ z =
        ((trivializationAt F N z).continuousLinearEquivAt ℝ z (hbmem z)).symm :=
      (Bundle.Trivialization.symm_continuousLinearEquivAt_eq'
        (e := trivializationAt F N z) (hb := hbmem z)).symm
    exact congrArg (fun f : F →L[ℝ] N z => f v) hEq
  obtain ⟨g, hgdef⟩ : ∃ g : ↥Z → F → M, g = fun z v =>
      ((TopPair.Hom.fst τ) (TotalSpace.mk' F z ((trivializationAt F N z).symmL ℝ z v)) : M) :=
    ⟨_, rfl⟩
  have hgz : ∀ z : ↥Z, g z = fun v : F =>
      ((TopPair.Hom.fst τ) (TotalSpace.mk' F z ((trivializationAt F N z).symmL ℝ z v)) : M) :=
    fun z => congrFun hgdef z
  have hexists : ∀ z : ↥Z, ∃ d : F →L[ℝ] (Fin n → ℝ),
      ∃ m : F ≃L[ℝ] i.isImmersion.NormalSpace z hninf,
        HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ) (g z) 0 d ∧
        (∀ v : F, q z (d v) =
          ((trivializationAt F N z).continuousLinearEquivAt ℝ z (hbmem z)).symm.toLinearEquiv v) ∧
        (∀ v : F, i.isImmersion.normalClassL z hninf (d v) = m v) := by
    intro z
    obtain ⟨d, hd1, hd2⟩ := hDeriv z
    have hde : ∀ v : F, q z (d v) =
        ((trivializationAt F N z).continuousLinearEquivAt ℝ z (hbmem z)).symm.toLinearEquiv v :=
      fun v => (hd2 v).trans (hsymm z v)
    obtain ⟨m, hm⟩ := existsNormalClassLCompEquiv i z hninf (q z) (hker z) d
      (((trivializationAt F N z).continuousLinearEquivAt ℝ z (hbmem z)).symm.toLinearEquiv) hde
    refine ⟨d, m, ?_, hde, hm⟩
    rw [hgz z]
    exact hd1
  choose d m hd using hexists
  have hg : ∀ z, Continuous (g z) := by
    intro z
    rw [hgz z]
    exact hOpen.continuous.comp
      ((FiberBundle.continuous_totalSpaceMk F N z).comp
        ((trivializationAt F N z).symmL ℝ z).continuous)
  have hg0 : ∀ z, g z 0 = i z := by
    intro z
    rw [hgz z]
    show TopPair.Hom.fst τ (TotalSpace.mk' F z ((trivializationAt F N z).symmL ℝ z 0)) = i z
    rw [map_zero, show TotalSpace.mk' F z (0 : N z) = zeroSection F N z from rfl, hZero z]
  have hgZ : ∀ z v, g z v ∈ Z → v = 0 := by
    intro z v hv
    rw [hgz z] at hv
    have h0 : (trivializationAt F N z).symmL ℝ z v = 0 := (hSupport _).mp hv
    refine ((trivializationAt F N z).continuousLinearEquivAt ℝ z (hbmem z)).symm.injective ?_
    rw [← hsymm z v, h0, map_zero]
  have hgf : ∀ z v, g z v ∈ Set.range ⇑i → v = 0 :=
    fun z v hv => hgZ z v (hrange ▸ hv)
  have horient : ∀ z : ↥Z,
      ((trivializationAt F N z).mapOrientation (Fin 2) (hbmem z) (oN z)).map (Fin 2)
        (m z).toLinearEquiv =
        (i.normalOrientation hninf hdim
          (oSmoothM.reindex (finCongr (by omega : n = (n - 2) + Module.finrank ℝ F)))
          oSmoothZ).reindex (finCongr hF) z := by
    intro z
    have hfInj : Function.Injective
        (mfderiv 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) i z).toLinearMap :=
      (i.isImmersion.isDiffImmersionAt (by simp) z).mfderiv_injective
    exact orientedTubeThomPoincareDual_absoluteDualClass_orient hn M oSmoothM Z i hninf hdim hF
      z (hN z) (q z) hfInj (hExact z) (hSurj z) oSmoothZ (oN z) (hNormalFirst z)
      (d z) (hd z).2.1 (m z) (hd z).2.2
  obtain ⟨W, -, Φ, hΦ⟩ :=
    TauCeti.SmoothEmbedding.exists_isNormalizedTube_subset (P := F) i hdim
      isOpen_univ (Set.subset_univ _)
  have hpull := fun z : ↥Z =>
    orientedTubeThomPoincareDual_absoluteDualClass_testPull M Z i hninf hdim hf hΦ hF
      ((i.normalOrientation hninf hdim
          (oSmoothM.reindex (finCongr (by omega : n = (n - 2) + Module.finrank ℝ F)))
          oSmoothZ).reindex (finCongr hF))
      oN τ a ha z (hbmem z) (g z) (hgz z) (hg z) (hg0 z) (hgZ z) (hgf z) (d z) (hd z).1 (m z)
      (hd z).2.2 (horient z)
  exact orientedTubeThomPoincareDual_absoluteDualClass_ofTests M Z i hninf hdim hf hrange hF
    ((i.normalOrientation hninf hdim
          (oSmoothM.reindex (finCongr (by omega : n = (n - 2) + Module.finrank ℝ F)))
          oSmoothZ).reindex (finCongr hF))
    a g hg hg0 hgZ hgf d (fun z => (hd z).1) m (fun z => (hd z).2.2) hpull

end HodgeAtoms
