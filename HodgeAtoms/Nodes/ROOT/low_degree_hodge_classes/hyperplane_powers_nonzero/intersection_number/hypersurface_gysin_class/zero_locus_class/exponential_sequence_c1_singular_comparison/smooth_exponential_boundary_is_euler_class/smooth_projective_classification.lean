module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_tautological_line_bundle_cpn
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Topology.Algebra.Projectivization
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.finite_projective_classifying_reduction.classification_from_spanning_sections
import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteSpan
import TauCeti.Topology.VectorBundle.ModelFiber
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Topology.Algebra.Module.FiniteDimension
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.api

@[expose] public section

open Bundle Module
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- A smooth complex line bundle over a compact Hausdorff second-countable finite-dimensional smooth real manifold has a smooth classifying map to some finite complex projective space. A finite smooth trivializing cover and a subordinate partition of unity give spanning global sections and hence the finite target; the pullback of the dual tautological bundle is smoothly complex-linearly isomorphic to the given bundle. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.smooth_projective_classification"]
theorem smoothProjectiveClassification (dMR : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M] [CompactSpace M]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1) :
    ∃ (n : ℕ) (hn : 1 ≤ n) (d : ℕ)
      (_ : ChartedSpace (Fin d → ℝ) (Projectivization ℂ (Fin (n + 1) → ℂ)))
      (_ : IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ (Projectivization ℂ (Fin (n + 1) → ℂ)))
      (K : Projectivization ℂ (Fin (n + 1) → ℂ) → Type)
      (_ : ∀ p, AddCommGroup (K p)) (_ : ∀ p, Module ℂ (K p))
      (_ : ∀ p, TopologicalSpace (K p)) (_ : TopologicalSpace (TotalSpace ℂ K))
      (_ : ∀ p, FiniteDimensional ℝ (K p))
      (_ : FiberBundle ℂ K) (_ : VectorBundle ℂ ℂ K) (_ : VectorBundle ℝ ℂ K)
      (_ : ContMDiffVectorBundle ∞ ℂ K 𝓘(ℝ, Fin d → ℝ))
      (_ : ∀ p, Module.finrank ℂ (K p) = 1),
      (letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
          hn).2.totalSpaceTopology
       letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
          hn).2.toFiberBundle
       ∃ ψ : ∀ p : Projectivization ℂ (Fin (n + 1) → ℂ), K p ≃ₗ[ℂ]
          (↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p),
        ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ))
            (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
            (fun z : TotalSpace ℂ K => (⟨z.1, ψ z.1 z.2⟩ :
              TotalSpace (ℂ →L[ℂ] ℂ)
                (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
                  ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))) ∧
          ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ))
            (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) ∞
            (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
                (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
                  ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) =>
              (⟨z.1, (ψ z.1).symm z.2⟩ : TotalSpace ℂ K))) ∧
      ∃ (f : M → Projectivization ℂ (Fin (n + 1) → ℂ))
        (_ : ContMDiff 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f)
        (φ : ∀ x, E x ≃ₗ[ℂ] K (f x)),
        ContMDiff (𝓘(ℝ, Fin dMR → ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) ∞
          (fun z : TotalSpace ℂ E => (⟨f z.1, φ z.1 z.2⟩ : TotalSpace ℂ K)) := by
  classical
  -- Evaluation at `1` identifies the endomorphism fibre `ℂ →L[ℂ] ℂ` with `ℂ`.
  let lev : (ℂ →L[ℂ] ℂ) ≃L[ℂ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun g => g 1
          map_add' := fun g₁ g₂ => rfl
          map_smul' := fun c g => rfl
          invFun := fun z => z • ContinuousLinearMap.id ℂ ℂ
          left_inv := fun g => by
            apply ContinuousLinearMap.ext
            intro x
            show (g 1) • x = g x
            have hx : g x = x * g 1 := by
              have h := map_smul g x (1 : ℂ)
              simpa [smul_eq_mul] using h
            rw [hx, smul_eq_mul, mul_comm]
          right_inv := fun z => by simp }
      continuous_toFun := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous
      continuous_invFun := continuous_id.smul continuous_const }
  -- A finite smooth family spanning each fibre over `ℝ`, from compactness.
  obtain ⟨m, s, hs⟩ := TauCeti.exists_fin_spanning_contMDiffSection
    (I := 𝓘(ℝ, Fin dMR → ℝ)) (F := ℂ) (V := E) (n := ∞)
  obtain ⟨n, hn, f, φ, hφ₁, hφ₂⟩ :=
    finiteProjectiveClassificationOfSpanningSections (L := E) m s hs
  -- The real charted structure on `ℂℙ^n` from its complex charts.
  have hfinrankR : Module.finrank ℝ (Fin n → ℂ) = Module.finrank ℝ (Fin (2 * n) → ℝ) := by
    rw [Module.finrank_pi_fintype, Module.finrank_fin_fun]
    simp [Complex.finrank_real_complex, mul_comm]
  let eR : (Fin n → ℂ) ≃L[ℝ] (Fin (2 * n) → ℝ) := ContinuousLinearEquiv.ofFinrankEq hfinrankR
  let PhiInf : (Fin n → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin (2 * n) → ℝ)⟯ (Fin (2 * n) → ℝ) :=
    { toEquiv := eR.toEquiv
      contMDiff_toFun := eR.contDiff.contMDiff
      contMDiff_invFun := eR.symm.contDiff.contMDiff }
  haveI : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    IsManifold.restrictScalars_of_ne_zero ∞ (by simp)
      (inferInstance : IsManifold 𝓘(ℂ, Fin n → ℂ) ω
        (Projectivization ℂ (Fin (n + 1) → ℂ)))
  letI hchart : ChartedSpace (Fin (2 * n) → ℝ) (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    PhiInf.toHomeomorph.chartedSpaceComp _
  have hman : IsManifold 𝓘(ℝ, Fin (2 * n) → ℝ) ∞
      (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    PhiInf.isManifold_chartedSpaceComp _
  have hfSM : ContMDiff 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, Fin (2 * n) → ℝ) ∞ f :=
    (PhiInf.contMDiff_chartedSpaceComp_iff).2 f.2
  -- The dual tautological bundle transported to model fibre `ℂ`.
  set W := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n hn).2 with hW
  letI := W.totalSpaceTopology
  letI := W.toFiberBundle
  letI := W.toVectorBundle
  letI topK : TopologicalSpace (TotalSpace ℂ
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)) :=
    TauCeti.totalSpaceModelFiberInduced (ℂ →L[ℂ] ℂ) ℂ
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
  letI hIndK := TauCeti.isInducing_totalSpaceModelFiberInduced (ℂ →L[ℂ] ℂ) ℂ
    (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
      ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
  letI fibK : FiberBundle ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
      ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) :=
    FiberBundle.ofModelFiberHomeomorph (ℂ →L[ℂ] ℂ) lev.toHomeomorph hIndK
  letI vecK : VectorBundle ℂ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
      ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) :=
    VectorBundle.ofModelFiberContinuousLinearEquiv (ℂ →L[ℂ] ℂ) lev hIndK
  letI vecKR : VectorBundle ℝ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
      ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) :=
    VectorBundle.restrictScalars ℝ ℂ ℂ
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
  have hKR : ContMDiffVectorBundle ∞ ℂ
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
      𝓘(ℝ, Fin (2 * n) → ℝ) := by
    -- The untransported dual tautological bundle is complex-analytic smooth:
    -- it is the Hom bundle of the tautological subbundle and the trivial bundle.
    have hWω : ContMDiffVectorBundle ω (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        𝓘(ℂ, Fin n → ℂ) :=
      HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn_snd_contMDiffVectorBundle
        n hn
    refine ⟨fun e e' he he' => ?_⟩
    have hatlas := FiberBundle.trivializationAtlas_ofModelFiberHomeomorph
      (ℂ →L[ℂ] ℂ) lev.toHomeomorph hIndK
    obtain ⟨τ₁, hτ₁, rfl⟩ := hatlas ▸ he.out
    obtain ⟨τ₂, hτ₂, rfl⟩ := hatlas ▸ he'.out
    haveI : MemTrivializationAtlas τ₁ := ⟨hτ₁⟩
    haveI : MemTrivializationAtlas τ₂ := ⟨hτ₂⟩
    haveI : MemTrivializationAtlas (τ₁.transModelFiber lev.toHomeomorph hIndK) :=
      ⟨hatlas.symm ▸ ⟨τ₁, hτ₁, rfl⟩⟩
    haveI : MemTrivializationAtlas (τ₂.transModelFiber lev.toHomeomorph hIndK) :=
      ⟨hatlas.symm ▸ ⟨τ₂, hτ₂, rfl⟩⟩
    have hC := hWω.contMDiffOn_coordChangeL τ₁ τ₂
    have hR := (hC.restrictScalars ℝ).of_le (m := ∞) le_top
    simp only [modelWithCornersSelf_restrictScalars] at hR
    let Ψ₂ :=
      (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ).comp
        ((lev.arrowCongr lev).toContinuousLinearMap.restrictScalars ℝ)
    have hA : ContMDiff 𝓘(ℝ, ((ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))) 𝓘(ℝ, ℂ →L[ℂ] ℂ) ∞
        ((lev.arrowCongr lev).toContinuousLinearMap.restrictScalars ℝ) :=
      ContinuousLinearMap.contMDiff _
    have hB : ContMDiff 𝓘(ℝ, ℂ →L[ℂ] ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
        (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ) :=
      ContinuousLinearMap.contMDiff _
    have hΨ : ContMDiff 𝓘(ℝ, ((ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ ⇑Ψ₂ :=
      hB.comp hA
    have hOrig : ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
        (Ψ₂ ∘ fun b => (τ₁.coordChangeL ℂ τ₂ b : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)))
        (τ₁.baseSet ∩ τ₂.baseSet) :=
      hΨ.comp_contMDiffOn hR
    have hfun : ∀ b, ((τ₁.transModelFiber lev.toHomeomorph hIndK).coordChangeL ℝ
          (τ₂.transModelFiber lev.toHomeomorph hIndK) b : ℂ →L[ℝ] ℂ)
        = Ψ₂ (τ₁.coordChangeL ℂ τ₂ b : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) := by
      intro b
      rw [← Bundle.Trivialization.restrictScalars_coordChangeL ℝ ℂ,
        Bundle.Trivialization.coordChangeL_transModelFiber_eq_arrowCongr τ₁ τ₂ lev hIndK b]
      rfl
    let hΦcd := PhiInf.chartedSpaceCompDiffeomorph (Projectivization ℂ (Fin (n + 1) → ℂ))
    have key : ContMDiffOn 𝓘(ℝ, Fin (2 * n) → ℝ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
        ((Ψ₂ ∘ fun b => (τ₁.coordChangeL ℂ τ₂ b : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))) ∘ hΦcd)
        (τ₁.baseSet ∩ τ₂.baseSet) := by
      refine (hΦcd.contMDiffOn_comp_diffeomorph_iff le_rfl).mpr ?_
      have hid : ⇑hΦcd.symm = id := Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm _ _
      rw [hid]
      simpa using hOrig
    simp only [Bundle.Trivialization.transModelFiber_baseSet]
    exact key.congr_mono (fun b _ => by
      rw [Diffeomorph.coe_chartedSpaceCompDiffeomorph]
      exact hfun b) (fun _ hx => hx)
  refine ⟨n, hn, 2 * n, hchart, hman,
    fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
      ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p,
    fun p => inferInstance, fun p => inferInstance, fun p => inferInstance, topK,
    fun p => inferInstance, fibK, vecK, vecKR, hKR,
    fun p => by
      show Module.finrank ℂ (↥p.submodule →L[ℂ] ℂ) = 1
      rw [ContinuousLinearMap.dual_finrank_eq, Projectivization.finrank_submodule],
    ?_, ?_⟩
  · refine ⟨fun p => LinearEquiv.refl ℂ _, ?_, ?_⟩
    · intro z₀
      rw [Bundle.contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_proj _, ?_⟩
      have htauM : ∀ z : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p),
          (trivializationAt (ℂ →L[ℂ] ℂ) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
            z₀.proj (⟨z.1, z.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
              (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
                ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))).2
          = lev.symm (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
              ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
              z₀.proj z).2 := by
        intro z
        have h := FiberBundle.trivializationAt_ofModelFiberHomeomorph_snd (ℂ →L[ℂ] ℂ)
          lev.toHomeomorph hIndK z₀.proj z
        rw [h]
        simp
      have hsm : ContMDiffAt (𝓘(ℝ, Fin (2 * n) → ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
          (fun z : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) =>
          (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
            z₀.proj z).2) z₀ :=
        (Bundle.contMDiffAt_totalSpace_iff.mp contMDiffAt_id).2
      have hlev : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℂ] ℂ) ∞ lev.symm
          (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
            z₀.proj z₀).2 :=
        (lev.symm.toContinuousLinearMap.restrictScalars ℝ).contMDiff _
      exact (hlev.comp z₀ hsm).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => htauM z)
    · intro z₀
      rw [Bundle.contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_proj _, ?_⟩
      have htauM : ∀ z : TotalSpace (ℂ →L[ℂ] ℂ)
            (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
              ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p),
          (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
            z₀.proj (⟨z.1, z.2⟩ : TotalSpace ℂ
              (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
                ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))).2
          = lev (trivializationAt (ℂ →L[ℂ] ℂ)
              (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
                ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
              z₀.proj z).2 := by
        intro z
        exact FiberBundle.trivializationAt_ofModelFiberHomeomorph_snd (ℂ →L[ℂ] ℂ)
          lev.toHomeomorph hIndK z₀.proj (⟨z.1, z.2⟩ : TotalSpace ℂ
            (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
              ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))
      have hsm : ContMDiffAt (𝓘(ℝ, Fin (2 * n) → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) 𝓘(ℝ, ℂ →L[ℂ] ℂ) ∞
          (fun z : TotalSpace (ℂ →L[ℂ] ℂ) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) =>
          (trivializationAt (ℂ →L[ℂ] ℂ) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
            z₀.proj z).2) z₀ :=
        (Bundle.contMDiffAt_totalSpace_iff.mp contMDiffAt_id).2
      have hlev : ContMDiffAt 𝓘(ℝ, ℂ →L[ℂ] ℂ) 𝓘(ℝ, ℂ) ∞ lev
          (trivializationAt (ℂ →L[ℂ] ℂ) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
            z₀.proj z₀).2 :=
        (lev.toContinuousLinearMap.restrictScalars ℝ).contMDiff _
      exact (hlev.comp z₀ hsm).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => htauM z)
  · refine ⟨⇑f, hfSM, φ, ?_⟩
    intro z₀
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨(hfSM.contMDiffAt).comp z₀ (contMDiffAt_proj _), ?_⟩
    have h1 := (Bundle.contMDiffAt_totalSpace_iff.mp (hφ₁ z₀)).2
    have htauK : ∀ z : TotalSpace ℂ E,
        (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
          (f z₀.proj) ⟨f z.proj, φ z.proj z.snd⟩).2
        = lev (trivializationAt (ℂ →L[ℂ] ℂ)
            (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
              ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
            (f z₀.proj) ⟨f z.proj, φ z.proj z.snd⟩).2 := by
      intro z
      exact FiberBundle.trivializationAt_ofModelFiberHomeomorph_snd (ℂ →L[ℂ] ℂ)
        lev.toHomeomorph hIndK _ _
    letI : FiberBundle (ℂ →L[ℂ] ℂ)
        ((⟨⇑f, f.2.continuous⟩ : C(M, Projectivization ℂ (Fin (n + 1) → ℂ))) *ᵖ
          (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] ℂ)) :=
      FiberBundle.pullback _
    have htaupb : ∀ z : TotalSpace ℂ E,
        (trivializationAt (ℂ →L[ℂ] ℂ) (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
          (f z₀.proj) ⟨f z.proj, φ z.proj z.snd⟩).2
        = (trivializationAt (ℂ →L[ℂ] ℂ)
            ((⟨⇑f, f.2.continuous⟩ : C(M, Projectivization ℂ (Fin (n + 1) → ℂ))) *ᵖ
              (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] ℂ))
            z₀.proj (⟨z.proj, φ z.proj z.snd⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
              ((⟨⇑f, f.2.continuous⟩ : C(M, Projectivization ℂ (Fin (n + 1) → ℂ))) *ᵖ
                (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] ℂ)))).2 := by
      intro z
      have h := (Bundle.Pullback.trivializationAt_snd
        (⟨⇑f, f.2.continuous⟩ : C(M, Projectivization ℂ (Fin (n + 1) → ℂ))) z₀.proj
        (⟨z.proj, φ z.proj z.snd⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
          ((⟨⇑f, f.2.continuous⟩ : C(M, Projectivization ℂ (Fin (n + 1) → ℂ))) *ᵖ
            (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] ℂ)))).symm
      simpa [Bundle.Pullback.lift] using h
    have hlev : ContMDiffAt 𝓘(ℝ, ℂ →L[ℂ] ℂ) 𝓘(ℝ, ℂ) ∞ lev
        (trivializationAt (ℂ →L[ℂ] ℂ)
          ((⟨⇑f, f.2.continuous⟩ : C(M, Projectivization ℂ (Fin (n + 1) → ℂ))) *ᵖ
            (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] ℂ))
          z₀.proj (⟨z₀.proj, φ z₀.proj z₀.snd⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
            ((⟨⇑f, f.2.continuous⟩ : C(M, Projectivization ℂ (Fin (n + 1) → ℂ))) *ᵖ
              (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] ℂ)))).2 :=
      (lev.toContinuousLinearMap.restrictScalars ℝ).contMDiff _
    exact (hlev.comp z₀ h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (htauK z).trans (congrArg (fun w => lev w) (htaupb z)))

end HodgeAtoms
