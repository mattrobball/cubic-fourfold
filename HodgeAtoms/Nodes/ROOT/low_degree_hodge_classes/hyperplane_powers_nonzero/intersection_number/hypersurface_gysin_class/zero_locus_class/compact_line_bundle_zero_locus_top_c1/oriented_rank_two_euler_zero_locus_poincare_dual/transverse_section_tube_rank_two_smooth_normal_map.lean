module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.Normalized
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Quotient
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.VectorBundle.Trivialization

public section

open Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

@[blueprint "transverse_section_tube_rank_two_smooth_normal_map"]
theorem transverseSectionTube_rankTwo_ofSmoothNormalMap
    {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, Fin n → ℝ)]
    (Z : Set M)
    [ChartedSpace (Fin (n - 2) → ℝ) ↥Z]
    [IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) ∞ ↥Z]
    (i : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - 2) → ℝ)
      𝓘(ℝ, Fin n → ℝ) ∞ ↥Z M)
    (hi : ∀ z : ↥Z, i z = (z : M))
    (ds : ∀ z : ↥Z,
      TangentSpace 𝓘(ℝ, Fin n → ℝ) (i z) →ₗ[ℝ] E (i z))
    (hds : ContMDiff
      ((𝓘(ℝ, Fin (n - 2) → ℝ)).prod (𝓘(ℝ, Fin n → ℝ)))
      ((𝓘(ℝ, Fin (n - 2) → ℝ)).prod (𝓘(ℝ, F))) ∞
      (fun p : TotalSpace (Fin n → ℝ)
          ((⇑i.toContinuousMap) *ᵖ
            (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)) =>
        TotalSpace.mk' F (E := (⇑i.toContinuousMap) *ᵖ E)
          p.proj (ds p.proj p.snd)))
    (hsurj : ∀ z : ↥Z, Function.Surjective (ds z))
    (hker : ∀ z : ↥Z,
      i.isImmersion.tangentRange z (by simp) = LinearMap.ker (ds z)) :
    let N := (⇑i.toContinuousMap) *ᵖ E
    ∃ τ : TauCeti.thomPair F N ⟶ TopPair.ofSubset (Zᶜ : Set (TopCat.of M)),
      Topology.IsOpenEmbedding (TopPair.Hom.fst τ) ∧
      (∀ z : ↥Z, (TopPair.Hom.fst τ) (zeroSection F N z) = i z) ∧
      (∀ y : TotalSpace F N, (TopPair.Hom.fst τ) y ∈ Z ↔ y.2 = 0) ∧
      ∀ z : ↥Z, ∃ d : F →L[ℝ] (Fin n → ℝ),
        HasMFDerivAt (M := F) (M' := M) 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ)
          (fun v : F => (TopPair.Hom.fst τ (TotalSpace.mk' F z
            ((trivializationAt F N z).symmL ℝ z v)) : M)) 0 d ∧
        ∀ v : F, ds z (d v) = (trivializationAt F N z).symmL ℝ z v := by
  classical
  have hnInf : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : Module.finrank ℝ (Fin 2 → ℝ)
      = Module.finrank ℝ (Fin n → ℝ) - Module.finrank ℝ (Fin (n - 2) → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  haveI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℝ) M
  haveI : IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) (∞ + 1) ↥Z := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) ∞ ↥Z)
  haveI : IsManifold 𝓘(ℝ, Fin n → ℝ) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M)
  haveI : ∀ z : ↥Z, T2Space (((⇑i.toContinuousMap) *ᵖ E) z) :=
    fun z => FiberBundle.t2Space F ((⇑i.toContinuousMap) *ᵖ E) z
  haveI : ∀ z : ↥Z, IsTopologicalAddGroup (((⇑i.toContinuousMap) *ᵖ E) z) :=
    fun z => VectorBundle.isTopologicalAddGroup ℝ F ((⇑i.toContinuousMap) *ᵖ E) z
  haveI : ∀ z : ↥Z, ContinuousSMul ℝ (((⇑i.toContinuousMap) *ᵖ E) z) :=
    fun z => VectorBundle.continuousSMul ℝ F ((⇑i.toContinuousMap) *ᵖ E) z
  letI := i.normalSpaceFiberBundle hnInf hdim
  haveI := i.normalSpaceVectorBundle hnInf hdim
  haveI := i.normalSpaceContMDiffVectorBundle (m := ∞) hnInf le_rfl hdim
  obtain ⟨W, _hWO, Φ, hΦ⟩ :=
    i.exists_isNormalizedTube_subset (P := Fin 2 → ℝ) hdim isOpen_univ (Set.subset_univ _)
  let eLin : ∀ z : ↥Z, i.isImmersion.NormalSpace z hnInf ≃ₗ[ℝ]
      (((⇑i.toContinuousMap) *ᵖ E) z) :=
    fun z => (Submodule.quotEquivOfEq _ _ (hker z)).trans
      ((ds z).quotKerEquivOfSurjective (hsurj z))
  have e_apply : ∀ (z : ↥Z) (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) (i z)),
      eLin z (i.isImmersion.normalClass z hnInf v) = ds z v := by
    intro z v
    rw [Manifold.IsImmersion.normalClass_apply]
    exact LinearMap.quotKerEquivOfSurjective_apply_mk (ds z) (hsurj z) v
  let e : ∀ z : ↥Z, i.isImmersion.NormalSpace z hnInf ≃L[ℝ]
      (((⇑i.toContinuousMap) *ᵖ E) z) :=
    fun z => (eLin z).toContinuousLinearEquiv
  have he_coe : ∀ (z : ↥Z) (w : i.isImmersion.NormalSpace z hnInf), e z w = eLin z w :=
    fun z w => rfl
  have he : ContMDiff (𝓘(ℝ, Fin (n - 2) → ℝ).prod 𝓘(ℝ, Fin 2 → ℝ))
      (𝓘(ℝ, Fin (n - 2) → ℝ).prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace (Fin 2 → ℝ) (fun x => i.isImmersion.NormalSpace x hnInf) =>
        TotalSpace.mk' F (E := (⇑i.toContinuousMap) *ᵖ E) p.proj (e p.proj p.snd)) := by
    rw [i.contMDiff_normalBundle_iff hnInf le_rfl hdim]
    have hcomp : (fun p : TotalSpace (Fin 2 → ℝ)
            (fun x => i.isImmersion.NormalSpace x hnInf) =>
          TotalSpace.mk' F (E := (⇑i.toContinuousMap) *ᵖ E) p.proj (e p.proj p.snd))
        ∘ i.normalQuotientMap hnInf
        = fun p : TotalSpace (Fin n → ℝ)
            ((⇑i.toContinuousMap) *ᵖ
              (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)) =>
          TotalSpace.mk' F (E := (⇑i.toContinuousMap) *ᵖ E) p.proj (ds p.proj p.snd) := by
      funext p
      rw [Function.comp_apply, TauCeti.SmoothEmbedding.normalQuotientMap_apply, he_coe]
      exact congrArg (TotalSpace.mk' F p.proj) (e_apply p.proj p.snd)
    rw [hcomp]
    exact hds
  let Ψ := TauCeti.bundleDiffeomorph e he
  let τmap : TotalSpace F ((⇑i.toContinuousMap) *ᵖ E) → M :=
    fun y => ((Φ (Ψ.symm y)) : M)
  have hτcont : Continuous τmap :=
    continuous_subtypeVal.comp (Φ.toHomeomorph.continuous.comp
      Ψ.symm.toHomeomorph.continuous)
  have hrange : Set.range (⇑i) = Z := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rw [hi z]
      exact z.property
    · intro hx
      exact ⟨⟨x, hx⟩, hi ⟨x, hx⟩⟩
  have hmem : ∀ y : TotalSpace F ((⇑i.toContinuousMap) *ᵖ E), τmap y ∈ Z ↔ y.2 = 0 := by
    intro y
    have h1 : τmap y ∈ Set.range (⇑i)
        ↔ Ψ.symm y ∈ Set.range (zeroSection (Fin 2 → ℝ)
          (fun x => i.isImmersion.NormalSpace x hnInf)) :=
      i.apply_mem_range_iff_of_apply_zeroSection hnInf hdim Φ hΦ.apply_zeroSection _
    rw [hrange] at h1
    rw [h1]
    constructor
    · rintro ⟨z, hz⟩
      have h2 : (Ψ.symm y).2 = 0 := by
        rw [← hz]
        rfl
      rw [TauCeti.bundleDiffeomorph_symm_apply] at h2
      change (e y.proj).symm y.2 = 0 at h2
      have h2' : (e y.proj).symm y.2 = 0 := h2
      have h3 : y.2 = (e y.proj) ((e y.proj).symm y.2) :=
        ((e y.proj).apply_symm_apply y.2).symm
      rw [h3, h2', map_zero]
    · intro hy
      refine ⟨y.proj, ?_⟩
      rw [TauCeti.bundleDiffeomorph_symm_apply]
      ext
      · rfl
      · apply heq_of_eq
        rw [hy]
        exact (map_zero _).symm
  have hB : Set.MapsTo τmap (TauCeti.zeroSectionCompl F ((⇑i.toContinuousMap) *ᵖ E)) Zᶜ := by
    intro y hy
    rw [TauCeti.mem_zeroSectionCompl] at hy
    exact fun hm => hy ((hmem y).1 hm)
  have happly : ∀ y : TotalSpace F ((⇑i.toContinuousMap) *ᵖ E),
      (TopPair.Hom.fst (TopPair.ofSubsetMap (TopCat.ofHom ⟨τmap, hτcont⟩) hB)) y = τmap y :=
    fun y => TopPair.ofSubsetMap_fst_apply (TopCat.ofHom ⟨τmap, hτcont⟩) hB y
  have hfstfun : ⇑(TopPair.Hom.fst (TopPair.ofSubsetMap (TopCat.ofHom ⟨τmap, hτcont⟩) hB))
      = τmap := funext happly
  dsimp only
  refine ⟨TopPair.ofSubsetMap (TopCat.ofHom ⟨τmap, hτcont⟩) hB, ?_, ?_, ?_, ?_⟩
  · have hopen : Topology.IsOpenEmbedding τmap :=
      (W.isOpen.isOpenEmbedding_subtypeVal.comp Φ.toHomeomorph.isOpenEmbedding).comp
        Ψ.symm.toHomeomorph.isOpenEmbedding
    rw [hfstfun]
    exact hopen
  · intro z
    rw [happly]
    show τmap (zeroSection F ((⇑i.toContinuousMap) *ᵖ E) z) = i z
    have hz : Ψ.symm (zeroSection F ((⇑i.toContinuousMap) *ᵖ E) z)
        = zeroSection (Fin 2 → ℝ) (fun x => i.isImmersion.NormalSpace x hnInf) z := by
      rw [TauCeti.bundleDiffeomorph_symm_apply]
      ext
      · rfl
      · apply heq_of_eq
        simp only [Bundle.zeroSection_snd]
        exact map_zero _
    show ((Φ (Ψ.symm (zeroSection F ((⇑i.toContinuousMap) *ᵖ E) z))) : M) = i z
    rw [hz]
    exact hΦ.apply_zeroSection z
  · intro y
    rw [happly]
    show τmap y ∈ Z ↔ y.2 = 0
    exact hmem y
  · intro z
    let ψP : (Fin 2 → ℝ) ≃L[ℝ] i.isImmersion.NormalSpace z hnInf :=
      (VectorBundle.continuousLinearEquivAt ℝ (Fin 2 → ℝ)
        (fun x => i.isImmersion.NormalSpace x hnInf) z).symm
    let ψF : F ≃L[ℝ] i.isImmersion.NormalSpace z hnInf :=
      ((VectorBundle.continuousLinearEquivAt ℝ F ((⇑i.toContinuousMap) *ᵖ E) z).symm).trans
        (e z).symm
    let θ : F ≃L[ℝ] (Fin 2 → ℝ) := ψF.trans ψP.symm
    have hθv : ∀ v : F, ψP (θ v)
        = (e z).symm ((VectorBundle.continuousLinearEquivAt ℝ F
          ((⇑i.toContinuousMap) *ᵖ E) z).symm v) := by
      intro v
      simp only [θ, ψF, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    have hcle : ∀ v : F, (VectorBundle.continuousLinearEquivAt ℝ F
          ((⇑i.toContinuousMap) *ᵖ E) z).symm v
        = (trivializationAt F ((⇑i.toContinuousMap) *ᵖ E) z).symmL ℝ z v := by
      intro v
      rw [VectorBundle.continuousLinearEquivAt_symm_apply,
        (trivializationAt F ((⇑i.toContinuousMap) *ᵖ E) z).symmL_apply
          (mem_baseSet_trivializationAt F ((⇑i.toContinuousMap) *ᵖ E) z)]
    obtain ⟨_, _, _, A, hAderiv, hAclass⟩ := hΦ.exists_hasMFDerivAt_apply_mk z ψP
    refine ⟨A.comp θ.toContinuousLinearMap, ?_, ?_⟩
    · have hcomp : (fun v : F => τmap (TotalSpace.mk' F z
            ((trivializationAt F ((⇑i.toContinuousMap) *ᵖ E) z).symmL ℝ z v)))
          = (fun w : (Fin 2 → ℝ) =>
            ((Φ (TotalSpace.mk' (Fin 2 → ℝ) z (ψP w))) : M)) ∘ θ := by
        funext v
        simp only [Function.comp_apply]
        show ((Φ (Ψ.symm (TotalSpace.mk' F z
            ((trivializationAt F ((⇑i.toContinuousMap) *ᵖ E) z).symmL ℝ z v)))) : M)
          = ((Φ (TotalSpace.mk' (Fin 2 → ℝ) z (ψP (θ v)))) : M)
        rw [TauCeti.bundleDiffeomorph_symm_apply, hθv, hcle]
      rw [hfstfun, hcomp]
      have hAderiv' : HasMFDerivAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin n → ℝ)
          (fun w : (Fin 2 → ℝ) => ((Φ (TotalSpace.mk' (Fin 2 → ℝ) z (ψP w))) : M))
          (θ 0) A := by
        rw [map_zero]
        exact hAderiv
      exact HasMFDerivAt.comp 0 hAderiv' θ.hasMFDerivAt
    · intro v
      have hclass := hAclass (θ v)
      have step1 : ds z ((A.comp θ.toContinuousLinearMap) v) = eLin z (ψP (θ v)) := by
        rw [← hclass]
        exact ((congrArg (eLin z) (Manifold.IsImmersion.normalClassL_apply i.isImmersion z
          hnInf (A (θ v)))).trans (e_apply z (A (θ v)))).symm
      rw [step1, hθv, ← he_coe,
        show (e z) ((e z).symm ((VectorBundle.continuousLinearEquivAt ℝ F
          ((⇑i.toContinuousMap) *ᵖ E) z).symm v))
          = (VectorBundle.continuousLinearEquivAt ℝ F ((⇑i.toContinuousMap) *ᵖ E) z).symm v
          from (e z).apply_symm_apply _, hcle]

end HodgeAtoms
