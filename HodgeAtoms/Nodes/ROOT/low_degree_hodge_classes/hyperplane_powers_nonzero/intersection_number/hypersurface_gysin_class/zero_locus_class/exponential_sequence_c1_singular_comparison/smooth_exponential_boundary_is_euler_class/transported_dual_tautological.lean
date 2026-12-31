module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_tautological_line_bundle_cpn
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Topology.Algebra.Projectivization
import TauCeti.Topology.VectorBundle.ModelFiber
import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.VectorBundle.RestrictScalars
import Mathlib.Topology.Algebra.Module.FiniteDimension
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.api

@[expose] public section

open Bundle Module
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- The dual tautological line bundle on `ℂℙ^n`, transported to model fibre `ℂ`, is a smooth
complex line bundle for the real smooth structure on `ℂℙ^n` obtained from its complex charts
by postcomposing with the continuous linear equivalence `(Fin n → ℂ) ≃L[ℝ] (Fin (2n) → ℝ)` of
finrank equality. The identity map of total spaces to the dual tautological bundle with model
fibre `ℂ →L[ℂ] ℂ` is inducing and smooth in both directions for this structure, and the
preferred trivializations read through evaluation at `1`. -/
@[blueprint "HodgeAtoms.transportedDualTautCPn"]
theorem transportedDualTautCPn (n : ℕ) (hn : 1 ≤ n) :
    ∃ (Φ : (Fin n → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin (2 * n) → ℝ)⟯ (Fin (2 * n) → ℝ))
      (instCS : ChartedSpace (Fin (2 * n) → ℝ) (Projectivization ℂ (Fin (n + 1) → ℂ)))
      (_ : IsManifold 𝓘(ℝ, Fin (2 * n) → ℝ) ∞ (Projectivization ℂ (Fin (n + 1) → ℂ)))
      (_ : TopologicalSpace (TotalSpace ℂ
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)))
      (_ : FiberBundle ℂ
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))
      (_ : VectorBundle ℂ ℂ
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))
      (_ : VectorBundle ℝ ℂ
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))
      (_ : ContMDiffVectorBundle ∞ ℂ
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        𝓘(ℝ, Fin (2 * n) → ℝ))
      (_ : ∀ p, FiniteDimensional ℝ
        ((fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) p)),
    letI := instCS
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
      hn).2.totalSpaceTopology
    letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
      hn).2.toFiberBundle
    instCS = Φ.toHomeomorph.chartedSpaceComp _ ∧
    Topology.IsInducing (fun z : TotalSpace ℂ
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) =>
      (⟨z.1, z.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))) ∧
    ContMDiff (𝓘(ℝ, Fin (2 * n) → ℝ).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, Fin (2 * n) → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
        (fun z : TotalSpace ℂ
          (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) =>
        (⟨z.1, z.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
          (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))) ∧
    ContMDiff (𝓘(ℝ, Fin (2 * n) → ℝ).prod 𝓘(ℝ, ℂ →L[ℂ] ℂ))
        (𝓘(ℝ, Fin (2 * n) → ℝ).prod 𝓘(ℝ, ℂ)) ∞
        (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
          (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) =>
        (⟨z.1, z.2⟩ : TotalSpace ℂ
          (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
            ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p))) ∧
    ∀ (p0 : Projectivization ℂ (Fin (n + 1) → ℂ))
      (z : TotalSpace ℂ
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)),
      (trivializationAt ℂ
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        p0 z).2 =
      ((trivializationAt (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        p0 ⟨z.1, z.2⟩).2) 1 := by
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
  -- The dual tautological bundle transported to model fibre `ℂ`.
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.totalSpaceTopology
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.toFiberBundle
  letI := (HodgeAtoms.TautologicalLineBundleCPn.smoothTautologicalLineBundleCPn n
    hn).2.toVectorBundle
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
  refine ⟨PhiInf, hchart, hman, topK, fibK, vecK, vecKR, hKR,
    fun p => inferInstance, rfl, hIndK, ?_, ?_, ?_⟩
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
          (trivializationAt (ℂ →L[ℂ] ℂ)
            (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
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
  · intro p0 z
    have h := FiberBundle.trivializationAt_ofModelFiberHomeomorph_snd (ℂ →L[ℂ] ℂ)
      lev.toHomeomorph hIndK p0 z
    exact h

end HodgeAtoms
