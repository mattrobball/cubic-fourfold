module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.complex_gysin_one_restrict
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.signed_euler_pullback
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.HolomorphicEmbedding
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.NormalOrientation
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.RestrictScalars
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Structure
public import HodgeAtoms.Nodes.«def».iritani.borel_finrank_le.stage_y
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.stage_normal_tangent
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_hNormal
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.Finrank
import SymplecticGeometry.LinearAlgebra.ComplexStructure.Orientation
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
import SymplecticGeometry.Topology.FiberBundle.Pullback

public section

set_option linter.style.haveILetI false

open Set CategoryTheory Manifold Bundle TauCeti MonoidalCategory
open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

namespace HodgeAtoms

theorem stageNormalFrames_continuousOn_pullback
    {Q D X W : Type}
    [TopologicalSpace Q] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace W]
    {e s b r : ℕ}
    [ChartedSpace (Fin e → ℂ) W] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω W]
    [ChartedSpace (Fin b → ℂ) X] [IsManifold 𝓘(ℂ, Fin b → ℂ) ω X]
    (fR : D → X) (g : C(Q, D)) (w0 : W)
    (L : (Fin (r + 1) → ℂ) →L[ℂ] (Fin e → ℂ))
    (SW : Fin (s + 1) → (Fin s → ℂ) × W → X)
    (hSWCont : ∀ i, ContMDiff
      ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) (𝓘(ℂ, Fin b → ℂ)) ω (SW i))
    (wf : Fin (s + 1) → Q → Fin s → ℂ)
    (U : Fin (s + 1) → Set Q) (hUopen : ∀ i, IsOpen (U i))
    (hwfcont : ∀ i, ContinuousOn (wf i) (U i))
    (Aclm : Fin (s + 1) → Q → (Fin (r + 1) → ℂ) →L[ℂ] (Fin b → ℂ))
    (hAclm_apply : ∀ i q v,
      Aclm i q v = mfderiv
        ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) (𝓘(ℂ, Fin b → ℂ))
        (SW i) (wf i q, w0) (0, L v))
    (hfbase : ∀ i q, q ∈ U i → fR (g q) = SW i (wf i q, w0)) :
    ∀ i : Fin (s + 1), ContinuousOn
      (fun z : Q × (Fin (r + 1) → ℂ) =>
        (⟨g z.1, Aclm i z.1 z.2⟩ : TotalSpace (Fin b → ℂ)
          (fR *ᵖ (TangentSpace (𝓘(ℝ, Fin b → ℂ)))))) (U i ×ˢ univ) := by
  haveI hsmooth1W : IsManifold (𝓘(ℝ, Fin e → ℂ)) 1 W := IsManifold.of_le le_top
  haveI hsmooth1Fs : IsManifold (𝓘(ℝ, Fin s → ℂ)) 1 (Fin s → ℂ) := IsManifold.of_le le_top
  haveI hsmooth1X : IsManifold (𝓘(ℝ, Fin b → ℂ)) 1 X := IsManifold.of_le le_top
  let Isrc := (𝓘(ℝ, Fin s → ℂ)).prod (𝓘(ℝ, Fin e → ℂ))
  have hn0 : (ω : ℕ∞ω) ≠ 0 := by simp
  have hSWContR : ∀ i, ContMDiff Isrc (𝓘(ℝ, Fin b → ℂ)) ω (SW i) := by
    intro i
    have h := (hSWCont i).restrictScalars ℝ
    rw [ModelWithCorners.restrictScalars_prod] at h
    simp only [modelWithCornersSelf_restrictScalars] at h
    exact h
  have hpsi : ∀ i, ContinuousOn (fun z : Q × (Fin (r + 1) → ℂ) =>
      (⟨(wf i z.1, w0), (0, L z.2)⟩ :
        TangentBundle Isrc ((Fin s → ℂ) × W))) (U i ×ˢ univ) := by
    intro i z0 hz0
    have hw_at : ContinuousAt (wf i) z0.1 :=
      (hwfcont i).continuousAt ((hUopen i).mem_nhds hz0.1)
    have hbase_at : ContinuousAt (fun z : Q × (Fin (r + 1) → ℂ) => wf i z.1) z0 :=
      hw_at.comp continuousAt_fst
    have h1 : ContinuousAt (fun z : Q × (Fin (r + 1) → ℂ) =>
        (⟨wf i z.1, (0 : Fin s → ℂ)⟩ :
          TangentBundle (𝓘(ℝ, Fin s → ℂ)) (Fin s → ℂ))) z0 := by
      have hsp : ContinuousAt (fun z : Q × (Fin (r + 1) → ℂ) =>
          ((wf i z.1, (0 : Fin s → ℂ)) : ModelProd (Fin s → ℂ) (Fin s → ℂ))) z0 :=
        hbase_at.prodMk (continuousAt_const (y := (0 : Fin s → ℂ)))
      have hsy : ContinuousAt (fun z : Q × (Fin (r + 1) → ℂ) =>
          (tangentBundleModelSpaceHomeomorph (𝓘(ℝ, Fin s → ℂ))).symm
            ((wf i z.1, (0 : Fin s → ℂ)) : ModelProd (Fin s → ℂ) (Fin s → ℂ))) z0 :=
        (tangentBundleModelSpaceHomeomorph (𝓘(ℝ, Fin s → ℂ))).symm.continuous.continuousAt.comp hsp
      exact hsy
    have h2 : ContinuousAt (fun z : Q × (Fin (r + 1) → ℂ) =>
        (⟨w0, L z.2⟩ : TangentBundle (𝓘(ℝ, Fin e → ℂ)) W)) z0 := by
      have hLv : ContinuousAt (fun z : Q × (Fin (r + 1) → ℂ) => L z.2) z0 :=
        L.continuous.continuousAt.comp continuousAt_snd
      exact (FiberBundle.continuous_totalSpaceMk (Fin e → ℂ)
        (TangentSpace (𝓘(ℝ, Fin e → ℂ))) w0).continuousAt.comp hLv
    have hpair : ContinuousAt (fun z : Q × (Fin (r + 1) → ℂ) =>
        ((⟨wf i z.1, (0 : Fin s → ℂ)⟩ :
            TangentBundle (𝓘(ℝ, Fin s → ℂ)) (Fin s → ℂ)),
          (⟨w0, L z.2⟩ : TangentBundle (𝓘(ℝ, Fin e → ℂ)) W))) z0 :=
      h1.prodMk h2
    have hcont : Continuous (equivTangentBundleProd (𝓘(ℝ, Fin s → ℂ)) (Fin s → ℂ)
        (𝓘(ℝ, Fin e → ℂ)) W).symm :=
      ContMDiff.continuous
        (contMDiff_equivTangentBundleProd_symm (n := (ω : ℕ∞ω)))
    change ContinuousWithinAt (fun z : Q × (Fin (r + 1) → ℂ) =>
        (⟨(wf i z.1, w0), (0, L z.2)⟩ :
          TangentBundle Isrc ((Fin s → ℂ) × W))) (U i ×ˢ univ) z0
    rw [show (fun z : Q × (Fin (r + 1) → ℂ) =>
          (⟨(wf i z.1, w0), (0, L z.2)⟩ :
            TangentBundle Isrc ((Fin s → ℂ) × W))) =
        (fun z =>
          (equivTangentBundleProd (𝓘(ℝ, Fin s → ℂ)) (Fin s → ℂ)
            (𝓘(ℝ, Fin e → ℂ)) W).symm
            ((⟨wf i z.1, (0 : Fin s → ℂ)⟩ :
                TangentBundle (𝓘(ℝ, Fin s → ℂ)) (Fin s → ℂ)),
              (⟨w0, L z.2⟩ : TangentBundle (𝓘(ℝ, Fin e → ℂ)) W))) from ?_]
    · exact (hcont.continuousAt.comp hpair).continuousWithinAt
    · funext z
      apply TotalSpace.ext
      · rfl
      · rfl
  intro i
  apply continuousOn_of_forall_continuousAt
  intro z0 hz0
  rw [Bundle.Pullback.continuousAt_iff]
  constructor
  · show ContinuousAt (fun z : Q × (Fin (r + 1) → ℂ) => g z.1) z0
    exact (g.continuous.comp continuous_fst).continuousAt
  · have hSopen : IsOpen (U i ×ˢ (univ : Set (Fin (r + 1) → ℂ))) :=
      (hUopen i).prod isOpen_univ
    have hpsi_at : ContinuousAt (fun z : Q × (Fin (r + 1) → ℂ) =>
        (⟨(wf i z.1, w0), (0, L z.2)⟩ :
          TangentBundle Isrc ((Fin s → ℂ) × W))) z0 :=
      (hpsi i).continuousAt (hSopen.mem_nhds hz0)
    have htan_global : Continuous (tangentMap Isrc (𝓘(ℝ, Fin b → ℂ)) (SW i)) :=
      (hSWContR i).continuous_tangentMap le_top
    let tan : Q × (Fin (r + 1) → ℂ) →
        TangentBundle (𝓘(ℝ, Fin b → ℂ)) X :=
      fun z => tangentMap Isrc (𝓘(ℝ, Fin b → ℂ)) (SW i)
        ⟨(wf i z.1, w0), (0, L z.2)⟩
    have htan_at : ContinuousAt tan z0 := htan_global.continuousAt.comp hpsi_at
    have hlift_eventually : (fun z : Q × (Fin (r + 1) → ℂ) =>
          Bundle.Pullback.lift fR (⟨g z.1, Aclm i z.1 z.2⟩ : TotalSpace (Fin b → ℂ)
            (fR *ᵖ (TangentSpace (𝓘(ℝ, Fin b → ℂ)))))) =ᶠ[𝓝 z0] tan := by
      have hU_nhds : U i ∈ 𝓝 z0.1 := (hUopen i).mem_nhds hz0.1
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU_nhds] with z hz
      have hbase_eq : fR (g z.1) = SW i (wf i z.1, w0) := hfbase i z.1 hz
      apply Bundle.TotalSpace.ext
      · exact hbase_eq
      · have hvec : (Bundle.Pullback.lift fR (⟨g z.1, Aclm i z.1 z.2⟩ :
              TotalSpace (Fin b → ℂ)
                (fR *ᵖ (TangentSpace (𝓘(ℝ, Fin b → ℂ)))))).snd =
            Aclm i z.1 z.2 := rfl
        have hvec2 : (tan z).snd =
            mfderiv Isrc (𝓘(ℝ, Fin b → ℂ)) (SW i) (wf i z.1, w0) (0, L z.2) := by
          dsimp only [tan]
          exact tangentMap_snd
        have hreal : mfderiv Isrc (𝓘(ℝ, Fin b → ℂ)) (SW i) (wf i z.1, w0) =
            (mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
              (𝓘(ℂ, Fin b → ℂ)) (SW i) (wf i z.1, w0)).restrictScalarsTangent ℝ := by
          have h := ((hSWCont i).mdifferentiableAt (x := (wf i z.1, w0)) hn0).mfderiv_restrictScalars ℝ
          have hdom : Isrc =
              ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))).restrictScalars ℝ := by
            rw [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars,
              modelWithCornersSelf_restrictScalars]
          have hcod : (𝓘(ℝ, Fin b → ℂ)) = (𝓘(ℂ, Fin b → ℂ)).restrictScalars ℝ := by
            rw [modelWithCornersSelf_restrictScalars]
          rw [hdom, hcod]
          exact h
        have hfun : (mfderiv Isrc (𝓘(ℝ, Fin b → ℂ)) (SW i) (wf i z.1, w0) :
              (Fin s → ℂ) × (Fin e → ℂ) → (Fin b → ℂ)) =
            (mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
              (𝓘(ℂ, Fin b → ℂ)) (SW i) (wf i z.1, w0) :
                (Fin s → ℂ) × (Fin e → ℂ) → (Fin b → ℂ)) := by
          rw [hreal]
          exact ContinuousLinearMap.coe_restrictScalarsTangent _
        have hval : mfderiv Isrc (𝓘(ℝ, Fin b → ℂ)) (SW i) (wf i z.1, w0) (0, L z.2) =
            mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
              (𝓘(ℂ, Fin b → ℂ)) (SW i) (wf i z.1, w0) (0, L z.2) :=
          congrArg (fun f : (Fin s → ℂ) × (Fin e → ℂ) → (Fin b → ℂ) => f (0, L z.2)) hfun
        have hAclm_eq : Aclm i z.1 z.2 =
            mfderiv Isrc (𝓘(ℝ, Fin b → ℂ)) (SW i) (wf i z.1, w0) (0, L z.2) := by
          rw [hAclm_apply i z.1 z.2, ← hval]
        exact heq_of_eq (hvec.trans (hAclm_eq.trans hvec2.symm))
    have hlift_at : ContinuousAt
        (fun z : Q × (Fin (r + 1) → ℂ) =>
          Bundle.Pullback.lift fR (⟨g z.1, Aclm i z.1 z.2⟩ : TotalSpace (Fin b → ℂ)
            (fR *ᵖ (TangentSpace (𝓘(ℝ, Fin b → ℂ)))))) z0 :=
      htan_at.congr_of_eventuallyEq hlift_eventually
    exact hlift_at

theorem stageNormalFrames_continuousOn_normal
    {Q D X : Type}
    [TopologicalSpace Q] [TopologicalSpace D] [TopologicalSpace X]
    {a b s : ℕ}
    [ChartedSpace (Fin a → ℂ) D] [IsManifold 𝓘(ℂ, Fin a → ℂ) ω D]
    [ChartedSpace (Fin b → ℂ) X] [IsManifold 𝓘(ℂ, Fin b → ℂ) ω X]
    (fR : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin a → ℂ) 𝓘(ℝ, Fin b → ℂ) ∞ D X)
    (hn : (∞ : ℕ∞ω) ≠ 0)
    (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] [FiniteDimensional ℝ P]
    [Fact (Module.finrank ℝ P = 2 * Module.finrank ℂ P)]
    [FiberBundle P (fun x => fR.isImmersion.NormalSpace x hn)]
    [VectorBundle ℝ P (fun x => fR.isImmersion.NormalSpace x hn)]
    (JN : TauCeti.Bundle.ContinuousComplexStructure P
      (fun x => fR.isImmersion.NormalSpace x hn))
    (g : C(Q, D))
    (Aclm : Fin (s + 1) → Q → P →L[ℂ] (Fin b → ℂ))
    (U : Fin (s + 1) → Set Q)
    (hTmap_cont : ∀ i, ContinuousOn
      (fun z : Q × P => (⟨g z.1, Aclm i z.1 z.2⟩ : TotalSpace (Fin b → ℂ)
        (fR *ᵖ (TangentSpace (𝓘(ℝ, Fin b → ℂ)))))) (U i ×ˢ univ))
    (σ : Fin (s + 1) → ∀ q : Q, P ≃L[ℂ] JN.Fiber (g q))
    (hσ : ∀ (i : Fin (s + 1)) (q : Q), q ∈ U i → ∀ x : P,
      σ i q x = fR.isImmersion.normalClass (g q) hn (Aclm i q x)) :
    ∀ i : Fin (s + 1), ContinuousOn
      (fun z : Q × P => (⟨g z.1, σ i z.1 z.2⟩ : TotalSpace P JN.Fiber))
      (U i ×ˢ univ) := by
  intro i
  have hnq_cont : Continuous (fR.normalQuotientMap (K := P) hn) :=
    (TauCeti.SmoothEmbedding.isQuotientMap_normalQuotientMap (K := P) fR hn).continuous
  have hcomp : ContinuousOn (fun z : Q × P =>
      fR.normalQuotientMap (K := P) hn
        (⟨g z.1, Aclm i z.1 z.2⟩ : TotalSpace (Fin b → ℂ)
          (fR *ᵖ (TangentSpace (𝓘(ℝ, Fin b → ℂ)))))) (U i ×ˢ univ) :=
    hnq_cont.comp_continuousOn (hTmap_cont i)
  have hcomp' : ContinuousOn (fun z : Q × P =>
      (⟨g z.1, (σ i z.1 z.2 : fR.isImmersion.NormalSpace (g z.1) hn)⟩ :
        TotalSpace P (fun x => fR.isImmersion.NormalSpace x hn))) (U i ×ˢ univ) := by
    refine hcomp.congr (fun z hz => ?_)
    simp only [TauCeti.SmoothEmbedding.normalQuotientMap_apply]
    exact congrArg
      (fun v => (⟨g z.1, v⟩ : TotalSpace P (fun x => fR.isImmersion.NormalSpace x hn)))
      (hσ i z.1 hz.1 z.2)
  have hhomeo : Continuous ((JN.totalSpaceHomeomorph P).symm) :=
    (JN.totalSpaceHomeomorph P).symm.continuous
  have hcomp'' : ContinuousOn (fun z : Q × P =>
      (JN.totalSpaceHomeomorph P).symm
        (⟨g z.1, (σ i z.1 z.2 : fR.isImmersion.NormalSpace (g z.1) hn)⟩ :
          TotalSpace P (fun x => fR.isImmersion.NormalSpace x hn))) (U i ×ˢ univ) :=
    hhomeo.comp_continuousOn hcomp'
  refine hcomp''.congr (fun z hz => ?_)
  dsimp only
  rw [TauCeti.Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_symm_apply]
  apply Bundle.TotalSpace.ext
  · rfl
  · exact heq_of_eq (JN.fiberEquiv_symm_apply (g z.1) ((σ i z.1) z.2)).symm

/-- **Normal frames along a fixed point.** Let `f : F → W` be an equivariant holomorphic embedding,
`y` a fixed point where the torus acts on the normal space by `t⁻¹`, and let the finite Borel
stages of `F` and `W` carry complex structures for which the affine slices are local
biholomorphisms. Along the stage of the point, the normal bundle of the stage map has a frame
over each affine slice, and the frames change by the ratios of the homogeneous coordinates. -/
theorem exists_stage_normal_frames {F W : Type}
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    (d e r s a b : ℕ) (he : e = d + (r + 1)) (hb : b = a + (r + 1))
    [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) W]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω W]
    (h : C(F, W)) (hh : ∀ (t : ℂˣ) (y : F), h (t • y) = t • h y)
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω h)
    (y : F) (hy : ∀ t : ℂˣ, t • y = y)
    (hact : ∀ t : ℂˣ,
      MDifferentiableAt 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin e → ℂ) (fun w : W => t • w) (h y))
    (hweight : ∀ t : ℂˣ,
      let A : (Fin e → ℂ) →L[ℂ] (Fin e → ℂ) :=
        mfderiv 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin e → ℂ) (fun w : W => t • w) (h y)
      let B : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ) :=
        mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) h y
      ∀ v : Fin e → ℂ, ∃ u : Fin d → ℂ, A v = ((t : ℂ)⁻¹) • v + B u)
    [ChartedSpace (Fin a → ℂ) (borelApproximation F s)]
    [IsManifold 𝓘(ℂ, Fin a → ℂ) ω (borelApproximation F s)]
    [ChartedSpace (Fin b → ℂ) (borelApproximation W s)]
    [IsManifold 𝓘(ℂ, Fin b → ℂ) ω (borelApproximation W s)]
    (hsliceF : ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := borelApproximation F s) (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin a → ℂ) ω
        (fun p : (Fin s → ℂ) × F =>
          let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
          (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
            ⟨v, by
              intro hv
              have h := congrFun hv i
              simp [v] at h⟩ p.2 : borelApproximation F s)))
    (hsliceW : ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := borelApproximation W s) (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        𝓘(ℂ, Fin b → ℂ) ω
        (fun p : (Fin s → ℂ) × W =>
          let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
          (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
            ⟨v, by
              intro hv
              have h := congrFun hv i
              simp [v] at h⟩ p.2 : borelApproximation W s)))
    (f : TauCeti.SmoothEmbedding 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) ω
      (borelApproximation F s) (borelApproximation W s))
    (hf : ∀ q, f q = borelApproximationMap h hh s q) :
    let D := borelApproximation F s
    let X := borelApproximation W s
    let g : C(borelApproximation PUnit.{1} s, borelApproximation F s) :=
      (borelApproximationMap (ContinuousMap.const PUnit.{1} y) (fun t _ => (hy t).symm) s).hom
    letI : IsManifold 𝓘(ℂ, Fin a → ℂ) ∞ D := IsManifold.of_le le_top
    letI : IsManifold 𝓘(ℂ, Fin b → ℂ) ∞ X := IsManifold.of_le le_top
    let fR := f.restrictScalars ℝ (n := ∞) le_top (by simp)
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    let P := Fin (r + 1) → ℂ
    let hdim : Module.finrank ℝ P =
        Module.finrank ℝ (Fin b → ℂ) - Module.finrank ℝ (Fin a → ℂ) := by
      simp only [P, finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]
      omega
    letI := fR.normalSpaceFiberBundle hn hdim
    letI := fR.normalSpaceVectorBundle hn hdim
    let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin b → ℂ) X
    let hJ := f.mapsTo_ofComplexManifold_tangentRange_restrictScalars (n := ∞) le_top (by simp) hn
    let JN := fR.normalComplexStructure hn J hdim hJ
    letI : Fact (Module.finrank ℝ P = 2 * Module.finrank ℂ P) :=
      ⟨finrank_real_eq_two_mul_finrank_complex⟩
    ∃ σ : Fin (s + 1) → ∀ q : borelApproximation PUnit.{1} s, P ≃L[ℂ] JN.Fiber (g q),
      (∀ i, ContinuousOn
        (fun z : borelApproximation PUnit.{1} s × P =>
          (⟨g z.1, σ i z.1 z.2⟩ : TotalSpace P JN.Fiber))
        ((finiteModelProjectiveProjection PUnit.{1} s ⁻¹'
          TauCeti.ComplexProjectiveSpace.affineOpen i) ×ˢ univ)) ∧
      ∀ i j q,
        finiteModelProjectiveProjection PUnit.{1} s q ∈
          TauCeti.ComplexProjectiveSpace.affineOpen i →
        finiteModelProjectiveProjection PUnit.{1} s q ∈
          TauCeti.ComplexProjectiveSpace.affineOpen j →
        ∀ x : P, σ i q x = σ j q (TauCeti.ComplexProjectiveSpace.ratio i j
          (finiteModelProjectiveProjection PUnit.{1} s q) • x) := by
  intro D X g fR hn P hdim J hJ JN
  classical
  letI := fR.normalSpaceFiberBundle hn hdim
  letI := fR.normalSpaceVectorBundle hn hdim
  letI : Fact (Module.finrank ℝ P = 2 * Module.finrank ℂ P) :=
    ⟨finrank_real_eq_two_mul_finrank_complex⟩
  -- ============ 1. Named affine slices (copies of the slice maps above) ============
  let SW : Fin (s + 1) → (Fin s → ℂ) × W → borelApproximation W s := fun i p =>
    let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
    (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
      ⟨v, by
        intro hv
        have h := congrFun hv i
        simp [v] at h⟩ p.2 : borelApproximation W s)
  let SF : Fin (s + 1) → (Fin s → ℂ) × F → borelApproximation F s := fun i p =>
    let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
    (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
      ⟨v, by
        intro hv
        have h := congrFun hv i
        simp [v] at h⟩ p.2 : borelApproximation F s)
  have hSW : ∀ i, IsLocalDiffeomorph
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin b → ℂ) ω (SW i) := fun i => hsliceW i
  have hSF : ∀ i, IsLocalDiffeomorph
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin a → ℂ) ω (SF i) := fun i => hsliceF i
  have hSWCont : ∀ i, ContMDiff
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin b → ℂ) ω (SW i) :=
    fun i => (hSW i).contMDiff
  have hSFCont : ∀ i, ContMDiff
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin a → ℂ) ω (SF i) :=
    fun i => (hSF i).contMDiff
  have hn0 : (ω : ℕ∞ω) ≠ 0 := by simp
  -- ============ 2. The chart coordinate map and its affine coordinates ============
  let α : Fin (s + 1) → (Fin s → ℂ) → borelApproximation PUnit.{1} s := fun i w =>
    (TauCeti.BalancedProduct.mk ℂˣ
      (⟨i.insertNth 1 w, by
        intro hv
        have h := congrFun hv i
        simp at h⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) PUnit.unit :
      borelApproximation PUnit.{1} s)
  have hαcont : ∀ i, Continuous (α i) := by
    intro i
    haveI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    have hins : Continuous fun w : Fin s → ℂ =>
        (⟨i.insertNth 1 w, by
          intro hv
          have h := congrFun hv i
          simp at h⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) :=
      Continuous.subtype_mk
        (Continuous.finInsertNth i (A := fun _ => ℂ) (f := fun _ => (1 : ℂ))
          (g := fun w : Fin s → ℂ => w) continuous_const continuous_id)
        (fun w hv => by have h := congrFun hv i; simp at h)
    exact (isOpenQuotientMap_balancedProductMk (G := ℂˣ)
        (E := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (A := PUnit.{1})).continuous.comp
      (hins.prodMk continuous_const)
  -- The affine coordinate vector of a point of the stage at the fixed point.
  have hfR : ∀ q, fR q = f q :=
    fun q => TauCeti.SmoothEmbedding.restrictScalars_apply f le_top (by simp) q
  -- ============ 3. The class of a representative and the projective ratios ============
  have hB : ∀ (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (z : PUnit.{1}),
      g (TauCeti.BalancedProduct.mk ℂˣ v z : borelApproximation PUnit.{1} s) =
        TauCeti.BalancedProduct.mk ℂˣ v y := by
    intro v z
    show (borelApproximationMap (ContinuousMap.const PUnit.{1} y)
      (fun t _ => (hy t).symm) s).hom (TauCeti.BalancedProduct.mk ℂˣ v z) = _
    exact borelApproximationMap_mk (ContinuousMap.const PUnit.{1} y)
      (fun t _ => (hy t).symm) s v z
  -- Lemma A: on a chart, the affine coordinates of `q` recover `q`.
  have hA : ∀ (i : Fin (s + 1)) (q : borelApproximation PUnit.{1} s),
      finiteModelProjectiveProjection PUnit.{1} s q ∈
        TauCeti.ComplexProjectiveSpace.affineOpen i →
        α i (fun j => TauCeti.ComplexProjectiveSpace.ratio i (i.succAbove j)
          (finiteModelProjectiveProjection PUnit.{1} s q)) = q := by
    intro i q hq
    refine TauCeti.BalancedProduct.ind (motive := fun q' :
        TauCeti.BalancedProduct ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) PUnit.{1} =>
      finiteModelProjectiveProjection PUnit.{1} s q' ∈
        TauCeti.ComplexProjectiveSpace.affineOpen i →
        α i (fun j => TauCeti.ComplexProjectiveSpace.ratio i (i.succAbove j)
          (finiteModelProjectiveProjection PUnit.{1} s q')) = q') ?_ q hq
    intro v z hq
    rw [TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff,
      ratio_finiteModelProjectiveProjection_mk] at hq
    have hvi : v.val i ≠ 0 := by
      by_contra h
      rw [h] at hq
      simp at hq
    have hsucc : ∀ j' : Fin (s + 1), j' ≠ i → ∃ j : Fin s, i.succAbove j = j' := by
      intro j' hj
      by_cases h : j' < i
      · exact ⟨j'.castPred (Fin.ne_of_lt (Nat.lt_of_lt_of_le h (Fin.le_last i))),
          Fin.succAbove_castPred_of_lt i j' h⟩
      · have hi : i < j' := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hj)
        exact ⟨j'.pred (Fin.ne_of_gt (i.zero_le.trans_lt hi)), Fin.succAbove_pred_of_lt i j' hi⟩
    have hw : i.insertNth 1 (fun j => TauCeti.ComplexProjectiveSpace.ratio i (i.succAbove j)
        (finiteModelProjectiveProjection PUnit.{1} s
          (TauCeti.BalancedProduct.mk ℂˣ v z))) = (v.val i)⁻¹ • v.val := by
      funext j'
      by_cases h' : j' = i
      · subst h'
        rw [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul]
        exact (inv_mul_cancel₀ hvi).symm
      · obtain ⟨j, rfl⟩ := hsucc j' h'
        rw [Fin.insertNth_apply_succAbove]
        show TauCeti.ComplexProjectiveSpace.ratio i (i.succAbove j)
            (finiteModelProjectiveProjection PUnit.{1} s
              (TauCeti.BalancedProduct.mk ℂˣ v z)) = (v.val i)⁻¹ * v.val (i.succAbove j)
        rw [ratio_finiteModelProjectiveProjection_mk, div_eq_mul_inv, mul_comm]
    refine (TauCeti.BalancedProduct.mk_eq_mk_iff).mpr
      ⟨Units.mk0 (v.val i)⁻¹ (inv_ne_zero hvi), ?_, Subsingleton.elim _ _⟩
    apply Subtype.ext
    show Units.mk0 (v.val i)⁻¹ (inv_ne_zero hvi) • (v.val : Fin (s + 1) → ℂ) =
      i.insertNth 1 (fun j => TauCeti.ComplexProjectiveSpace.ratio i (i.succAbove j)
        (finiteModelProjectiveProjection PUnit.{1} s
          (TauCeti.BalancedProduct.mk ℂˣ v z)))
    rw [hw]
    funext j'
    simp only [Pi.smul_apply, Units.smul_mk0, smul_eq_mul]

  -- Lemma C: the stage map is the slice of the point.
  have hC : ∀ (i : Fin (s + 1)) (w : Fin s → ℂ),
      f (g (α i w)) = SW i (w, h y) := by
    intro i w
    have h1 : α i w = TauCeti.BalancedProduct.mk ℂˣ
        ⟨i.insertNth 1 w, by
          intro hv
          have hh := congrFun hv i
          simp at hh⟩ PUnit.unit := rfl
    rw [hf, h1, hB, borelApproximationMap_mk]
    rfl
  -- the slice of the point in the stage is the stage of the point
  have hSFg : ∀ (i : Fin (s + 1)) (q : borelApproximation PUnit.{1} s),
      finiteModelProjectiveProjection PUnit.{1} s q ∈
        TauCeti.ComplexProjectiveSpace.affineOpen i →
      SF i (fun j => TauCeti.ComplexProjectiveSpace.ratio i (i.succAbove j)
          (finiteModelProjectiveProjection PUnit.{1} s q), y) = g q := by
    intro i q hq
    have h1 : g (α i (fun j => TauCeti.ComplexProjectiveSpace.ratio i (i.succAbove j)
        (finiteModelProjectiveProjection PUnit.{1} s q))) = g q := by
      rw [hA i q hq]
    have h3 : α i (fun j => TauCeti.ComplexProjectiveSpace.ratio i (i.succAbove j)
        (finiteModelProjectiveProjection PUnit.{1} s q)) =
        TauCeti.BalancedProduct.mk ℂˣ
          (⟨i.insertNth 1 (fun j => TauCeti.ComplexProjectiveSpace.ratio i (i.succAbove j)
            (finiteModelProjectiveProjection PUnit.{1} s q)), by
          intro hv
          have hh := congrFun hv i
          simp at hh⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) PUnit.unit := rfl
    rw [h3] at h1
    have h2 := hB ⟨i.insertNth 1 (fun j => TauCeti.ComplexProjectiveSpace.ratio i (i.succAbove j)
        (finiteModelProjectiveProjection PUnit.{1} s q)), by
      intro hv
      have hh := congrFun hv i
      simp at hh⟩ PUnit.unit
    show (TauCeti.BalancedProduct.mk ℂˣ
        (⟨i.insertNth 1 (fun j => TauCeti.ComplexProjectiveSpace.ratio i (i.succAbove j)
          (finiteModelProjectiveProjection PUnit.{1} s q)), by
        intro hv
        have hh := congrFun hv i
        simp at hh⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) y :
        borelApproximation F s) = g q
    rw [← h2]
    exact h1
  -- stage is `f` disjoint-union chart compatible: `f ∘ SF i = SW i ∘ Prod.map id h`
  have hsec : ∀ i, ⇑f ∘ SF i =
      SW i ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) h := by
    intro i
    funext p
    rcases p with ⟨w', x'⟩
    show f (SF i (w', x')) = SW i ((Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) h) (w', x'))
    have h4 : borelApproximationMap h hh s (SF i (w', x')) = TauCeti.BalancedProduct.mk ℂˣ
        ⟨i.insertNth 1 w', by
          intro hv
          have hh := congrFun hv i
          simp at hh⟩ (h x') := borelApproximationMap_mk h hh s
        (⟨i.insertNth 1 w', by
          intro hv
          have hh := congrFun hv i
          simp at hh⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) x'
    rw [hf]
    exact h4
  -- ============ 4. A linear complement to the differential of h at y ============
  have hhy_fixed : ∀ t : ℂˣ, t • h y = h y := by
    intro t
    have ht := hh t y
    rw [hy t] at ht
    exact ht.symm
  let B : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ) :=
    mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) h y
  have hBinj : Function.Injective B :=
    hemb.isImmersion.mfderiv_injective hn0 y
  let RB : Submodule ℂ (Fin e → ℂ) := LinearMap.range B.toLinearMap
  haveI : IsClosed (RB : Set (Fin e → ℂ)) :=
    Submodule.isClosed_of_finiteDimensional (𝕜 := ℂ) RB
  have hRBrank : Module.finrank ℂ RB = d := by
    change Module.finrank ℂ (LinearMap.range B.toLinearMap) = d
    rw [LinearMap.finrank_range_of_inj (f := B.toLinearMap) (by exact hBinj)]
    simp only [Module.finrank_fin_fun]
  let Q := (Fin e → ℂ) ⧸ RB
  haveI : T2Space Q := inferInstance
  have hQrank : Module.finrank ℂ Q = r + 1 := by
    change Module.finrank ℂ ((Fin e → ℂ) ⧸ RB) = r + 1
    rw [Submodule.finrank_quotient, hRBrank]
    simp only [Module.finrank_fin_fun]
    omega
  have hPrank : Module.finrank ℂ P = r + 1 := by
    simp only [P, Module.finrank_fin_fun]
  have hPQ : Module.finrank ℂ P = Module.finrank ℂ Q := by
    rw [hPrank, hQrank]
  let eQ : P ≃L[ℂ] Q := ContinuousLinearEquiv.ofFinrankEq hPQ
  have hrangeQ : (RB.mkQL : (Fin e → ℂ) →ₗ[ℂ] Q).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine Submodule.Quotient.induction_on RB y ?_
    intro x
    exact ⟨x, rfl⟩
  obtain ⟨sec, hsecQ⟩ := ContinuousLinearMap.exists_rightInverse_of_surjective RB.mkQL hrangeQ
  have hsecQ_apply : ∀ y : Q, RB.mkQL (sec y) = y := by
    intro y
    have h := DFunLike.congr_fun hsecQ y
    have h2 : (ContinuousLinearMap.id ℂ Q) y = y := rfl
    rw [h2] at h
    exact h
  let L : P →L[ℂ] (Fin e → ℂ) := sec.comp eQ.toContinuousLinearMap
  have hLQ : ∀ x : P, RB.mkQL (L x) = eQ x := by
    intro x
    change RB.mkQL (sec (eQ x)) = eQ x
    exact hsecQ_apply (eQ x)
  have hLzero : ∀ x : P, (L x : Fin e → ℂ) ∈ RB → x = 0 := by
    intro x hx
    have hz : RB.mkQL (L x) = 0 := by
      rw [Submodule.mkQL_apply]
      change (Submodule.Quotient.mk (L x) : Q) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact hx
    have heq : eQ x = 0 := by rw [← hLQ x, hz]
    exact eQ.injective (by simpa using heq)
  -- ============ 5. The affine chart coordinates and the slice of the point ============
  let prj := finiteModelProjectiveProjection PUnit.{1} s
  let U : Fin (s + 1) → Set (borelApproximation PUnit.{1} s) :=
    fun i => prj ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen i
  have hUopen : ∀ i, IsOpen (U i) := fun i =>
    (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen i).preimage prj.continuous
  let wf : Fin (s + 1) → borelApproximation PUnit.{1} s → Fin s → ℂ :=
    fun i q j => TauCeti.ComplexProjectiveSpace.ratio i (i.succAbove j) (prj q)
  have hwfcont : ∀ i, ContinuousOn (wf i) (U i) := by
    intro i
    rw [continuousOn_pi]
    intro j
    exact (TauCeti.ComplexProjectiveSpace.continuousOn_ratio i (i.succAbove j)).comp
      prj.continuous.continuousOn (fun q hq => hq)
  -- The tangent range of the real form is the tangent range of the holomorphic map.
  have htang_eq : ∀ x : borelApproximation F s,
      (fR.isImmersion.tangentRange x hn :
          Set (TangentSpace (𝓘(ℝ, Fin b → ℂ)) (fR x))) =
        (f.isImmersion.tangentRange x (by simp) :
          Set (TangentSpace (𝓘(ℂ, Fin b → ℂ)) (f x))) := by
    intro x
    exact TauCeti.SmoothEmbedding.coe_tangentRange_restrictScalars
      (𝕜 := ℝ) (n := ∞) (m := ω) f le_top (by simp) x hn (by simp)
  -- ============ 6. The algebraic vector of normal class and its complex structure ============
  let Aclm : Fin (s + 1) → borelApproximation PUnit.{1} s → P →L[ℂ] (Fin b → ℂ) :=
    fun i q =>
      (mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
        (𝓘(ℂ, Fin b → ℂ)) (SW i) (wf i q, h y)).comp
        ((ContinuousLinearMap.inr ℂ (Fin s → ℂ) (Fin e → ℂ)).comp L)
  let fiberEquivC : ∀ q : borelApproximation PUnit.{1} s,
      letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
        (JN.almostComplexStructureAt (g q)).complexModule
      fR.isImmersion.NormalSpace (g q) hn ≃L[ℂ] JN.Fiber (g q) := by
    intro q
    letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).complexModule
    exact
      { toFun := fun v => (show JN.Fiber (g q) from v)
        invFun := fun v => (show fR.isImmersion.NormalSpace (g q) hn from v)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        continuous_toFun := by
          change Continuous (id : fR.isImmersion.NormalSpace (g q) hn →
            fR.isImmersion.NormalSpace (g q) hn)
          exact continuous_id
        continuous_invFun := by
          change Continuous (id : fR.isImmersion.NormalSpace (g q) hn →
            fR.isImmersion.NormalSpace (g q) hn)
          exact continuous_id }
  have hVrank : ∀ q : borelApproximation PUnit.{1} s,
      letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
        (JN.almostComplexStructureAt (g q)).complexModule
      Module.finrank ℂ (fR.isImmersion.NormalSpace (g q) hn) = r + 1 := by
    intro q
    letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).complexModule
    haveI : IsScalarTower ℝ ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).complexModule_isScalarTower
    have hreal : Module.finrank ℝ (fR.isImmersion.NormalSpace (g q) hn) =
        Module.finrank ℝ P :=
      fR.finrank_normalSpace_eq hn hdim (g q)
    have hp : Module.finrank ℝ P = 2 * (r + 1) := by
      simp only [P, finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]
    have htwo : Module.finrank ℝ (fR.isImmersion.NormalSpace (g q) hn) =
        2 * Module.finrank ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      finrank_real_eq_two_mul_finrank_complex
    omega
  have hFiberRank : ∀ q : borelApproximation PUnit.{1} s,
      Module.finrank ℂ (JN.Fiber (g q)) = r + 1 := by
    intro q
    letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).complexModule
    have hV := hVrank q
    exact (fiberEquivC q).toLinearEquiv.finrank_eq.symm.trans hV
  have hcomplex_apply : ∀ (q : borelApproximation PUnit.{1} s) (w : Fin b → ℂ),
      JN.almostComplexStructureAt (g q) (fR.isImmersion.normalClass (g q) hn w) =
        fR.isImmersion.normalClass (g q) hn (Complex.I • w) := by
    intro q w
    have h1 : J (fR (g q)) w = Complex.I • w := by
      have h2 := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
        (E := Fin b → ℂ) (M := X) (fR (g q)) w
      simpa [J] using h2
    have h2 : JN.almostComplexStructureAt (g q) (fR.isImmersion.normalClass (g q) hn w) =
        fR.normalComplexStructureAt hn J (g q) (hJ (g q))
          (fR.isImmersion.normalClass (g q) hn w) := by
      rw [TauCeti.Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply]
      rw [show JN (g q) = fR.normalComplexStructure hn J hdim hJ (g q) from rfl]
      rw [TauCeti.SmoothEmbedding.normalComplexStructure_apply]
    rw [h2, TauCeti.SmoothEmbedding.normalComplexStructureAt_normalClass (hJ (g q)) w, h1]
  let mkLin : ∀ (i : Fin (s + 1)) (q : borelApproximation PUnit.{1} s),
      letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
        (JN.almostComplexStructureAt (g q)).complexModule
      P →ₗ[ℂ] fR.isImmersion.NormalSpace (g q) hn := by
    intro i q
    letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).complexModule
    haveI : IsScalarTower ℝ ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).complexModule_isScalarTower
    exact
      { toFun := fun x => fR.isImmersion.normalClass (g q) hn (Aclm i q x)
        map_add' := by
          intro x x'
          have h := map_add (fR.isImmersion.normalClass (g q) hn)
            (Aclm i q x) (Aclm i q x')
          rw [(Aclm i q).map_add]
          exact h
        map_smul' := by
          intro z x
          let w := Aclm i q x
          have hstd : (z : ℂ) • w = z.re • w + z.im • (Complex.I • w) :=
            (Complex.re_smul_add_im_smul z w).symm
          calc
            fR.isImmersion.normalClass (g q) hn (Aclm i q (z • x))
                = fR.isImmersion.normalClass (g q) hn (z • Aclm i q x) := by
                  rw [(Aclm i q).map_smul z x]
            _ = fR.isImmersion.normalClass (g q) hn
                  (z.re • Aclm i q x + z.im • (Complex.I • Aclm i q x)) := by
                  rw [hstd]
            _ = z.re • fR.isImmersion.normalClass (g q) hn (Aclm i q x) +
                  z.im • fR.isImmersion.normalClass (g q) hn
                    (Complex.I • Aclm i q x) := by
                  have h1 := (fR.isImmersion.normalClass (g q) hn).map_add
                    (z.re • Aclm i q x) (z.im • (Complex.I • Aclm i q x))
                  have h2 := (fR.isImmersion.normalClass (g q) hn).map_smul
                    z.re (Aclm i q x)
                  have h3 := (fR.isImmersion.normalClass (g q) hn).map_smul
                    z.im (Complex.I • Aclm i q x)
                  exact h1.trans (congrArg₂ (· + ·) h2 h3)
            _ = z.re • fR.isImmersion.normalClass (g q) hn (Aclm i q x) +
                  z.im • JN.almostComplexStructureAt (g q)
                    (fR.isImmersion.normalClass (g q) hn (Aclm i q x)) := by
                  rw [hcomplex_apply q (Aclm i q x)]
            _ = z • fR.isImmersion.normalClass (g q) hn (Aclm i q x) :=
                  (TauCeti.AlmostComplexStructure.complexModule_smul_def
                    (JN.almostComplexStructureAt (g q)) z
                    (fR.isImmersion.normalClass (g q) hn (Aclm i q x))).symm }
  have mkLin_inj : ∀ (i : Fin (s + 1)) (q : borelApproximation PUnit.{1} s) (hq : q ∈ U i),
      Function.Injective (mkLin i q) := by
    intro i q hq x x' hxx'
    have hxy' : fR.isImmersion.normalClass (g q) hn (Aclm i q x) =
        fR.isImmersion.normalClass (g q) hn (Aclm i q x') := hxx'
    let z := x - x'
    have hsub' : (Aclm i q z : TangentSpace (𝓘(ℝ, Fin b → ℂ)) (fR (g q))) =
        (Aclm i q x : TangentSpace (𝓘(ℝ, Fin b → ℂ)) (fR (g q))) -
          (Aclm i q x' : TangentSpace (𝓘(ℝ, Fin b → ℂ)) (fR (g q))) :=
      (Aclm i q).map_sub x x'
    have hmap : fR.isImmersion.normalClass (g q) hn
        ((Aclm i q x : TangentSpace (𝓘(ℝ, Fin b → ℂ)) (fR (g q))) -
          (Aclm i q x' : TangentSpace (𝓘(ℝ, Fin b → ℂ)) (fR (g q)))) =
        fR.isImmersion.normalClass (g q) hn (Aclm i q x) -
          fR.isImmersion.normalClass (g q) hn (Aclm i q x') :=
      map_sub (fR.isImmersion.normalClass (g q) hn) (Aclm i q x) (Aclm i q x')
    have hx0 : fR.isImmersion.normalClass (g q) hn (Aclm i q z) = 0 := by
      rw [hsub', hmap, hxy', sub_self]
    have hmemR : Aclm i q z ∈ fR.isImmersion.tangentRange (g q) hn :=
      (fR.isImmersion.normalClass_eq_zero_iff (g q) hn (Aclm i q z)).mp hx0
    have hmem_set : Aclm i q z ∈
        (fR.isImmersion.tangentRange (g q) hn :
          Set (TangentSpace (𝓘(ℝ, Fin b → ℂ)) (fR (g q)))) := hmemR
    rw [htang_eq (g q)] at hmem_set
    have hmem_f : Aclm i q z ∈ f.isImmersion.tangentRange (g q) (by simp) := hmem_set
    obtain ⟨u, hu⟩ :=
      (f.isImmersion.mem_tangentRange_iff (g q) (by simp) (Aclm i q z)).mp hmem_f
    have hstage_f : borelApproximationMap h hh s = ⇑f :=
      funext (fun q' => (hf q').symm)
    have hfd : mfderiv (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ)) (⇑f) (g q) =
        mfderiv (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ)) (borelApproximationMap h hh s) (g q) :=
      mfderiv_congr (funext hf)
    have hgSF : SF i (wf i q, y) = g q := hSFg i q hq
    have hAclm_apply : Aclm i q z =
        mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) (𝓘(ℂ, Fin b → ℂ))
          (SW i) (wf i q, h y) (0, L z) := by
      change (mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
        (𝓘(ℂ, Fin b → ℂ)) (SW i) (wf i q, h y))
        ((ContinuousLinearMap.inr ℂ (Fin s → ℂ) (Fin e → ℂ)) (L z)) = _
      rw [ContinuousLinearMap.inr_apply]
    have hv : ∃ u' : TangentSpace (𝓘(ℂ, Fin a → ℂ)) (SF i (wf i q, y)),
        mfderiv (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ))
            (borelApproximationMap h hh s) (SF i (wf i q, y)) u' =
          mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
            (𝓘(ℂ, Fin b → ℂ)) (SW i) (wf i q, h y) (0, L z) := by
      refine ⟨u, ?_⟩
      have hu' : mfderiv (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ))
          (borelApproximationMap h hh s) (SF i (wf i q, y)) u = Aclm i q z := by
        rw [hgSF, ← hfd]
        exact hu
      rw [hu', hAclm_apply]
    have hstage_cont : ContMDiff (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ)) ω
        (borelApproximationMap h hh s) :=
      (TauCeti.SmoothEmbedding.contMDiff f).congr (fun q' => (hf q').symm)
    have hsec_stage : (borelApproximationMap h hh s) ∘ SF i =
        SW i ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) h := by
      rw [hstage_f]
      exact hsec i
    obtain ⟨u0, hu0⟩ := HodgeAtoms.stage_tangent_of_fixed_charts
      (f := h) (hfol := hemb.isImmersion.contMDiff)
      (stage := borelApproximationMap h hh s) (hstage := hstage_cont)
      (sy := SF i) (sz := SW i) (hsy := hSF i) (hsz := hSW i)
      (hsec := hsec_stage) (y := y) (w := wf i q) (v := L z) (hv := hv)
    have hz0 : z = 0 := hLzero z ⟨u0, hu0⟩
    exact sub_eq_zero.mp hz0
  have fiberEquivC_apply : ∀ (q : borelApproximation PUnit.{1} s)
      (v : fR.isImmersion.NormalSpace (g q) hn),
      letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
        (JN.almostComplexStructureAt (g q)).complexModule
      fiberEquivC q v = (show JN.Fiber (g q) from v) := by
    intro q v
    dsimp only [fiberEquivC]
    rfl
  have hCSmulV : ∀ q : borelApproximation PUnit.{1} s,
      letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
        (JN.almostComplexStructureAt (g q)).complexModule
      ContinuousSMul ℂ (fR.isImmersion.NormalSpace (g q) hn) := by
    intro q
    letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).complexModule
    haveI : T2Space (fR.isImmersion.NormalSpace (g q) hn) := inferInstance
    haveI : FiniteDimensional ℝ (fR.isImmersion.NormalSpace (g q) hn) := inferInstance
    have hJcont : Continuous (fun v : fR.isImmersion.NormalSpace (g q) hn =>
        JN.almostComplexStructureAt (g q) v) :=
      LinearMap.continuous_of_finiteDimensional
        (JN.almostComplexStructureAt (g q)).toLinearMap
    refine ⟨?_⟩
    have hcont : Continuous (fun p : ℂ × fR.isImmersion.NormalSpace (g q) hn =>
        p.1.re • p.2 + p.1.im • (JN.almostComplexStructureAt (g q) p.2)) :=
      ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
        ((Complex.continuous_im.comp continuous_fst).smul (hJcont.comp continuous_snd))
    exact hcont.congr (fun p =>
      (TauCeti.AlmostComplexStructure.complexModule_smul_def
        (JN.almostComplexStructureAt (g q)) p.1 p.2).symm)
  let σOn : ∀ (i : Fin (s + 1)) (q : borelApproximation PUnit.{1} s), q ∈ U i →
      P ≃L[ℂ] JN.Fiber (g q) := by
    intro i q hq
    letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).complexModule
    haveI : IsScalarTower ℝ ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).complexModule_isScalarTower
    haveI : FiniteDimensional ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).finiteDimensional_complexModule
    haveI : T2Space (fR.isImmersion.NormalSpace (g q) hn) := inferInstance
    haveI : ContinuousSMul ℂ (fR.isImmersion.NormalSpace (g q) hn) := hCSmulV q
    have hrankV : Module.finrank ℂ P =
        Module.finrank ℂ (fR.isImmersion.NormalSpace (g q) hn) := by
      rw [hPrank]
      rw [hVrank q]
    let eqV : P ≃L[ℂ] fR.isImmersion.NormalSpace (g q) hn :=
      (LinearEquiv.ofInjectiveOfFinrankEq (mkLin i q) (mkLin_inj i q hq)
        hrankV).toContinuousLinearEquiv
    exact eqV.trans (fiberEquivC q)
  let σ : Fin (s + 1) → ∀ q : borelApproximation PUnit.{1} s,
      P ≃L[ℂ] JN.Fiber (g q) := fun i q =>
    if hq : q ∈ U i then σOn i q hq
    else
      letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
        (JN.almostComplexStructureAt (g q)).complexModule
      haveI : IsScalarTower ℝ ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
        (JN.almostComplexStructureAt (g q)).complexModule_isScalarTower
      haveI : FiniteDimensional ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
        (JN.almostComplexStructureAt (g q)).finiteDimensional_complexModule
      haveI : T2Space (fR.isImmersion.NormalSpace (g q) hn) := inferInstance
      haveI : ContinuousSMul ℂ (fR.isImmersion.NormalSpace (g q) hn) := hCSmulV q
      have hrankV : Module.finrank ℂ P =
          Module.finrank ℂ (fR.isImmersion.NormalSpace (g q) hn) := by
        rw [hPrank]
        rw [hVrank q]
      let eqV : P ≃L[ℂ] fR.isImmersion.NormalSpace (g q) hn :=
        ContinuousLinearEquiv.ofFinrankEq hrankV
      eqV.trans (fiberEquivC q)
  have σ_apply_of_mem : ∀ (i : Fin (s + 1)) (q : borelApproximation PUnit.{1} s)
      (hq : q ∈ U i) (x : P),
      σ i q x = fR.isImmersion.normalClass (g q) hn (Aclm i q x) := by
    intro i q hq x
    have hσ : σ i q = σOn i q hq := by simp [σ, hq]
    rw [hσ]
    dsimp only [σOn]
    letI : Module ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).complexModule
    haveI : IsScalarTower ℝ ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).complexModule_isScalarTower
    haveI : FiniteDimensional ℂ (fR.isImmersion.NormalSpace (g q) hn) :=
      (JN.almostComplexStructureAt (g q)).finiteDimensional_complexModule
    haveI : T2Space (fR.isImmersion.NormalSpace (g q) hn) := inferInstance
    haveI : ContinuousSMul ℂ (fR.isImmersion.NormalSpace (g q) hn) := hCSmulV q
    have hrankV : Module.finrank ℂ P =
        Module.finrank ℂ (fR.isImmersion.NormalSpace (g q) hn) := by
      rw [hPrank, hVrank q]
    have hlin : (((LinearEquiv.ofInjectiveOfFinrankEq (mkLin i q)
        (mkLin_inj i q hq) hrankV).toContinuousLinearEquiv) x) =
        fR.isImmersion.normalClass (g q) hn (Aclm i q x) := by
      rw [LinearEquiv.coe_toContinuousLinearEquiv']
      exact rfl
    rw [ContinuousLinearEquiv.trans_apply, hlin]
    exact fiberEquivC_apply q _
  -- ============ 7. Ratio identities on projective charts ============
  have ratio_ne_zero : ∀ (i j : Fin (s + 1)) (q : borelApproximation PUnit.{1} s),
      q ∈ U i → q ∈ U j →
        TauCeti.ComplexProjectiveSpace.ratio i j (prj q) ≠ 0 := by
    intro i j q
    refine TauCeti.BalancedProduct.ind (motive := fun q' =>
      q' ∈ U i → q' ∈ U j → TauCeti.ComplexProjectiveSpace.ratio i j (prj q') ≠ 0) ?_ q
    intro v z hi hj
    have hi0 : v.val i ≠ 0 := by
      have hii : TauCeti.ComplexProjectiveSpace.ratio i i
          (prj (TauCeti.BalancedProduct.mk ℂˣ v z)) ≠ 0 :=
        (TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff i
          (prj (TauCeti.BalancedProduct.mk ℂˣ v z))).mp hi
      rw [ratio_finiteModelProjectiveProjection_mk] at hii
      intro h0
      apply hii
      rw [h0, zero_div]
    have hj0 : v.val j ≠ 0 := by
      have hjj : TauCeti.ComplexProjectiveSpace.ratio j j
          (prj (TauCeti.BalancedProduct.mk ℂˣ v z)) ≠ 0 :=
        (TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff j
          (prj (TauCeti.BalancedProduct.mk ℂˣ v z))).mp hj
      rw [ratio_finiteModelProjectiveProjection_mk] at hjj
      intro h0
      apply hjj
      rw [h0, zero_div]
    rw [ratio_finiteModelProjectiveProjection_mk]
    exact div_ne_zero hj0 hi0
  have ratio_mul : ∀ (i j : Fin (s + 1)) (q : borelApproximation PUnit.{1} s),
      q ∈ U i → q ∈ U j →
        TauCeti.ComplexProjectiveSpace.ratio i j (prj q) *
          TauCeti.ComplexProjectiveSpace.ratio j i (prj q) = 1 := by
    intro i j q
    refine TauCeti.BalancedProduct.ind (motive := fun q' =>
      q' ∈ U i → q' ∈ U j →
        TauCeti.ComplexProjectiveSpace.ratio i j (prj q') *
          TauCeti.ComplexProjectiveSpace.ratio j i (prj q') = 1) ?_ q
    intro v z hi hj
    have hi0 : v.val i ≠ 0 := by
      have hii : TauCeti.ComplexProjectiveSpace.ratio i i
          (prj (TauCeti.BalancedProduct.mk ℂˣ v z)) ≠ 0 :=
        (TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff i
          (prj (TauCeti.BalancedProduct.mk ℂˣ v z))).mp hi
      rw [ratio_finiteModelProjectiveProjection_mk] at hii
      intro h0
      apply hii
      rw [h0, zero_div]
    have hj0 : v.val j ≠ 0 := by
      have hjj : TauCeti.ComplexProjectiveSpace.ratio j j
          (prj (TauCeti.BalancedProduct.mk ℂˣ v z)) ≠ 0 :=
        (TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff j
          (prj (TauCeti.BalancedProduct.mk ℂˣ v z))).mp hj
      rw [ratio_finiteModelProjectiveProjection_mk] at hjj
      intro h0
      apply hjj
      rw [h0, zero_div]
    rw [ratio_finiteModelProjectiveProjection_mk, ratio_finiteModelProjectiveProjection_mk]
    rw [div_mul_div_comm, mul_comm (v.val j) (v.val i), div_self (mul_ne_zero hi0 hj0)]
  -- The transition between the affine slices on two overlapping charts.
  have slice_transition : ∀ (i j : Fin (s + 1)) (q : borelApproximation PUnit.{1} s),
      ∀ (hi : q ∈ U i) (hj : q ∈ U j) (z : W),
        SW i (wf i q, z) =
          SW j (wf j q,
            ((Units.mk0 (TauCeti.ComplexProjectiveSpace.ratio j i (prj q))
              (ratio_ne_zero j i q hj hi) : ℂˣ)) • z) := by
    intro i j q
    refine TauCeti.BalancedProduct.ind (motive := fun q' =>
      ∀ (hi : q' ∈ U i) (hj : q' ∈ U j) (z : W),
        SW i (wf i q', z) =
          SW j (wf j q',
            ((Units.mk0 (TauCeti.ComplexProjectiveSpace.ratio j i (prj q'))
              (ratio_ne_zero j i q' hj hi) : ℂˣ)) • z)) ?_ q
    intro v zP hi hj zW
    have hi0 : v.val i ≠ 0 := by
      have hii : TauCeti.ComplexProjectiveSpace.ratio i i
          (prj (TauCeti.BalancedProduct.mk ℂˣ v zP)) ≠ 0 :=
        (TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff i
          (prj (TauCeti.BalancedProduct.mk ℂˣ v zP))).mp hi
      rw [ratio_finiteModelProjectiveProjection_mk] at hii
      intro h0
      apply hii
      rw [h0, zero_div]
    have hj0 : v.val j ≠ 0 := by
      have hjj : TauCeti.ComplexProjectiveSpace.ratio j j
          (prj (TauCeti.BalancedProduct.mk ℂˣ v zP)) ≠ 0 :=
        (TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff j
          (prj (TauCeti.BalancedProduct.mk ℂˣ v zP))).mp hj
      rw [ratio_finiteModelProjectiveProjection_mk] at hjj
      intro h0
      apply hjj
      rw [h0, zero_div]
    let su : ℂˣ := Units.mk0 (TauCeti.ComplexProjectiveSpace.ratio j i
      (prj (TauCeti.BalancedProduct.mk ℂˣ v zP))) (ratio_ne_zero j i _ hj hi)
    have hvec : ∀ (k : Fin (s + 1)), v.val k ≠ 0 →
        (fun l : Fin (s + 1) =>
          (k.insertNth 1 (wf k (TauCeti.BalancedProduct.mk ℂˣ v zP)) : Fin (s + 1) → ℂ) l) =
            (v.val k)⁻¹ • v.val := by
      intro k hk0
      funext l
      by_cases hlk : l = k
      · subst hlk
        rw [Fin.insertNth_apply_same]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [inv_mul_cancel₀ hk0]
      · obtain ⟨j0, rfl⟩ := Fin.exists_succAbove_eq hlk
        rw [Fin.insertNth_apply_succAbove]
        change TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j0)
            (prj (TauCeti.BalancedProduct.mk ℂˣ v zP)) =
          (v.val k)⁻¹ * v.val (k.succAbove j0)
        rw [ratio_finiteModelProjectiveProjection_mk]
        rw [div_eq_mul_inv, mul_comm]
    have hui : (fun l : Fin (s + 1) =>
          (i.insertNth 1 (wf i (TauCeti.BalancedProduct.mk ℂˣ v zP)) : Fin (s + 1) → ℂ) l) =
            (v.val i)⁻¹ • v.val := hvec i hi0
    have huj : (fun l : Fin (s + 1) =>
          (j.insertNth 1 (wf j (TauCeti.BalancedProduct.mk ℂˣ v zP)) : Fin (s + 1) → ℂ) l) =
            (v.val j)⁻¹ • v.val := hvec j hj0
    have hsu_val : (su : ℂ) = v.val i / v.val j := by
      dsimp only [su]
      rw [Units.val_mk0]
      exact ratio_finiteModelProjectiveProjection_mk PUnit.{1} s v zP j i
    have hsu_inv : ((su⁻¹ : ℂˣ) : ℂ) = v.val j / v.val i := by
      rw [Units.val_inv_eq_inv_val, hsu_val, inv_div]
    have hunit : (⟨i.insertNth 1 (wf i (TauCeti.BalancedProduct.mk ℂˣ v zP)),
          by
            intro hv
            have h := congrFun hv i
            simp at h⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) =
        su⁻¹ • (⟨j.insertNth 1 (wf j (TauCeti.BalancedProduct.mk ℂˣ v zP)),
          by
            intro hv
            have h := congrFun hv j
            simp at h⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) := by
      apply Subtype.ext
      funext l
      show (i.insertNth 1 (wf i (TauCeti.BalancedProduct.mk ℂˣ v zP)) : Fin (s + 1) → ℂ) l =
        ((su⁻¹ : ℂˣ) : ℂ) * (j.insertNth 1 (wf j (TauCeti.BalancedProduct.mk ℂˣ v zP)) :
          Fin (s + 1) → ℂ) l
      have h1 : (i.insertNth 1 (wf i (TauCeti.BalancedProduct.mk ℂˣ v zP)) :
          Fin (s + 1) → ℂ) l = (v.val i)⁻¹ * v.val l := by
        have h := congrFun hui l
        simpa only [Pi.smul_apply, smul_eq_mul] using h
      have h2 : (j.insertNth 1 (wf j (TauCeti.BalancedProduct.mk ℂˣ v zP)) :
          Fin (s + 1) → ℂ) l = (v.val j)⁻¹ * v.val l := by
        have h := congrFun huj l
        simpa only [Pi.smul_apply, smul_eq_mul] using h
      rw [h1, h2, hsu_inv]
      field_simp [hi0, hj0]
    change TauCeti.BalancedProduct.mk ℂˣ
        (⟨i.insertNth 1 (wf i (TauCeti.BalancedProduct.mk ℂˣ v zP)),
          by
            intro hv
            have h := congrFun hv i
            simp at h⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) zW =
      TauCeti.BalancedProduct.mk ℂˣ
        (⟨j.insertNth 1 (wf j (TauCeti.BalancedProduct.mk ℂˣ v zP)),
          by
            intro hv
            have h := congrFun hv j
            simp at h⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (su • zW)
    rw [hunit, TauCeti.BalancedProduct.mk_smul_left]
    congr 1
  -- ============ 8. Change of normal frames on overlaps ============
  have hchange : ∀ (i j : Fin (s + 1)) (q : borelApproximation PUnit.{1} s),
      q ∈ U i → q ∈ U j → ∀ x : P,
        σ i q x = σ j q (TauCeti.ComplexProjectiveSpace.ratio i j (prj q) • x) := by
    intro i j q hi hj x
    let su : ℂˣ := Units.mk0 (TauCeti.ComplexProjectiveSpace.ratio j i (prj q))
      (ratio_ne_zero j i q hj hi)
    have hsu_inv : ((su : ℂ)⁻¹) = TauCeti.ComplexProjectiveSpace.ratio i j (prj q) := by
      have hval : (su : ℂ) = TauCeti.ComplexProjectiveSpace.ratio j i (prj q) := by
        dsimp only [su]
        rw [Units.val_mk0]
      rw [hval]
      exact inv_eq_of_mul_eq_one_left (ratio_mul i j q hi hj)
    have hAclm_apply_gen : ∀ (k : Fin (s + 1)) (q' : borelApproximation PUnit.{1} s) (v : P),
        Aclm k q' v = mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
          (𝓘(ℂ, Fin b → ℂ)) (SW k) (wf k q', h y) (0, L v) := by
      intro k q' v
      change (mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
        (𝓘(ℂ, Fin b → ℂ)) (SW k) (wf k q', h y))
        ((ContinuousLinearMap.inr ℂ (Fin s → ℂ) (Fin e → ℂ)) (L v)) = _
      rw [ContinuousLinearMap.inr_apply]
    have hpartial : ∀ (k : Fin (s + 1)) (w : Fin s → ℂ) (n : Fin e → ℂ),
        mfderiv (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin b → ℂ))
            (fun z : W => SW k (w, z)) (h y) n =
          mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
            (𝓘(ℂ, Fin b → ℂ)) (SW k) (w, h y) (0, n) := by
      intro k w n
      have hdiff_g : MDifferentiableAt (𝓘(ℂ, Fin e → ℂ))
          ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
          (fun z : W => (w, z)) (h y) := by
        simpa using (mdifferentiableAt_const (I := 𝓘(ℂ, Fin e → ℂ))
          (I' := 𝓘(ℂ, Fin s → ℂ)) (c := w) (x := h y)).prodMk
          (mdifferentiableAt_id (I := 𝓘(ℂ, Fin e → ℂ)) (x := h y))
      have hdiff_S : MDifferentiableAt
          ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) (𝓘(ℂ, Fin b → ℂ))
          (SW k) (w, h y) := (hSWCont k).mdifferentiableAt hn0
      have hincl : mfderiv (𝓘(ℂ, Fin e → ℂ))
          ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
          (fun z : W => (w, z)) (h y) n = (0, n) :=
        mfderiv_prodMk_right_apply (I := 𝓘(ℂ, Fin s → ℂ)) (I' := 𝓘(ℂ, Fin e → ℂ))
          (x := w) (y := h y) n
      have he := mfderiv_comp_apply (x := h y) (g := SW k)
        (f := fun z : W => (w, z)) hdiff_S hdiff_g n
      rw [hincl] at he
      exact he
    have hslice_fun : (fun z : W => SW i (wf i q, z)) =
        (fun z : W => SW j (wf j q, su • z)) := by
      funext z
      exact slice_transition i j q hi hj z
    have hmf_eq : mfderiv (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin b → ℂ))
        (fun z : W => SW i (wf i q, z)) (h y) =
        mfderiv (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin b → ℂ))
          (fun z : W => SW j (wf j q, su • z)) (h y) :=
      mfderiv_congr hslice_fun
    have hact_diff : MDifferentiableAt (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin e → ℂ))
        (fun z : W => su • z) (h y) := hact su
    have hdiff_gj : MDifferentiableAt (𝓘(ℂ, Fin e → ℂ))
        ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
        (fun z : W => (wf j q, z)) (h y) := by
      simpa using (mdifferentiableAt_const (I := 𝓘(ℂ, Fin e → ℂ))
        (I' := 𝓘(ℂ, Fin s → ℂ)) (c := wf j q) (x := h y)).prodMk
        (mdifferentiableAt_id (I := 𝓘(ℂ, Fin e → ℂ)) (x := h y))
    have hdiff_partj : MDifferentiableAt (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin b → ℂ))
        (fun z : W => SW j (wf j q, z)) (h y) :=
      ((hSWCont j).mdifferentiableAt hn0).comp (h y) hdiff_gj
    have hright_eval :
        mfderiv (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin b → ℂ))
          (fun z : W => SW j (wf j q, su • z)) (h y) (L x) =
        mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
          (𝓘(ℂ, Fin b → ℂ)) (SW j) (wf j q, h y) (0,
            mfderiv (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin e → ℂ))
              (fun z : W => su • z) (h y) (L x)) := by
      have he := mfderiv_comp_apply (x := h y)
        (g := fun z : W => SW j (wf j q, z)) (f := fun z : W => su • z)
        (by simpa [hhy_fixed su] using hdiff_partj) hact_diff (L x)
      rw [hhy_fixed su] at he
      have hstep2 : mfderiv (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin b → ℂ))
          (fun z : W => SW j (wf j q, z)) (h y)
          (mfderiv (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin e → ℂ))
            (fun z : W => su • z) (h y) (L x)) =
          mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
            (𝓘(ℂ, Fin b → ℂ)) (SW j) (wf j q, h y) (0,
              mfderiv (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin e → ℂ))
                (fun z : W => su • z) (h y) (L x)) :=
        hpartial j (wf j q) (mfderiv (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin e → ℂ))
          (fun z : W => su • z) (h y) (L x))
      exact he.trans hstep2
    have hdiff_slice_x :
        mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
            (𝓘(ℂ, Fin b → ℂ)) (SW i) (wf i q, h y) (0, L x) =
        mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
            (𝓘(ℂ, Fin b → ℂ)) (SW j) (wf j q, h y) (0,
              mfderiv (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin e → ℂ))
                (fun z : W => su • z) (h y) (L x)) := by
      have hmf_eval := congrArg (fun T => T (L x)) hmf_eq
      exact (hpartial i (wf i q) (L x)).symm.trans (hmf_eval.trans hright_eval)
    have hweight_su : ∃ u : Fin d → ℂ,
        mfderiv (𝓘(ℂ, Fin e → ℂ)) (𝓘(ℂ, Fin e → ℂ))
            (fun z : W => su • z) (h y) (L x) =
          ((su : ℂ)⁻¹) • (L x) + B u :=
      hweight su (L x)
    obtain ⟨u, hu⟩ := hweight_su
    let tvec : Fin b → ℂ := mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
      (𝓘(ℂ, Fin b → ℂ)) (SW j) (wf j q, h y) (0, B u)
    have hLinv : L (TauCeti.ComplexProjectiveSpace.ratio i j (prj q) • x) =
        ((su : ℂ)⁻¹) • L x := by
      rw [← hsu_inv]
      exact (L.map_smul _ _)
    have hAclm_eq : Aclm i q x = Aclm j q
        (TauCeti.ComplexProjectiveSpace.ratio i j (prj q) • x) + tvec := by
      rw [hAclm_apply_gen i q x, hdiff_slice_x, hu]
      have hsplit : ((0, ((su : ℂ)⁻¹) • L x + B u) =
          (((0, ((su : ℂ)⁻¹) • L x) :
              TangentSpace ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) (wf j q, h y)) +
            ((0, B u) :
              TangentSpace ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) (wf j q, h y)))) := by
        show ((0 : Fin s → ℂ), ((su : ℂ)⁻¹) • L x + B u) =
          ((0 : Fin s → ℂ), ((su : ℂ)⁻¹) • L x) + ((0 : Fin s → ℂ), B u)
        ext <;> simp
      rw [hsplit]
      have hadd : mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
            (𝓘(ℂ, Fin b → ℂ)) (SW j) (wf j q, h y)
            (((0, ((su : ℂ)⁻¹) • L x) :
                TangentSpace ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) (wf j q, h y)) +
              ((0, B u) :
                TangentSpace ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) (wf j q, h y))) =
          mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
            (𝓘(ℂ, Fin b → ℂ)) (SW j) (wf j q, h y)
            ((0, ((su : ℂ)⁻¹) • L x) :
              TangentSpace ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) (wf j q, h y)) +
          mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
            (𝓘(ℂ, Fin b → ℂ)) (SW j) (wf j q, h y)
            ((0, B u) :
              TangentSpace ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) (wf j q, h y)) :=
        ContinuousLinearMap.map_add _ _ _
      rw [hadd]
      have hfirst : mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
          (𝓘(ℂ, Fin b → ℂ)) (SW j) (wf j q, h y) (0, ((su : ℂ)⁻¹) • L x) =
          Aclm j q (TauCeti.ComplexProjectiveSpace.ratio i j (prj q) • x) := by
        rw [hAclm_apply_gen j q
          (TauCeti.ComplexProjectiveSpace.ratio i j (prj q) • x), hLinv]
      rw [hfirst]
      rfl
    -- The term from the weight is tangent to the stage image.
    have hstage_f : borelApproximationMap h hh s = ⇑f :=
      funext (fun q' => (hf q').symm)
    have hstage_cont : ContMDiff (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ)) ω
        (borelApproximationMap h hh s) :=
      (TauCeti.SmoothEmbedding.contMDiff f).congr (fun q' => (hf q').symm)
    have hsec_stage_j : (borelApproximationMap h hh s) ∘ SF j =
        SW j ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) h := by
      rw [hstage_f]
      exact hsec j
    have hprod_eval : mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin d → ℂ)))
        ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) h) (wf j q, y) (0, u) =
        (0, B u) := by
      rw [HodgeAtoms.mfderiv_prodMap_id_eq h hemb.isImmersion.contMDiff (wf j q) y]
      rfl
    have hgSFj : SF j (wf j q, y) = g q := hSFg j q hj
    have hdiff_stage : mfderiv (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ))
        (borelApproximationMap h hh s) (SF j (wf j q, y)) =
        mfderiv (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ)) (⇑f) (g q) := by
      rw [hgSFj]
      exact (mfderiv_congr (funext hf)).symm
    have hSF_mdiff : MDifferentiableAt ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin d → ℂ)))
        (𝓘(ℂ, Fin a → ℂ)) (SF j) (wf j q, y) :=
      (hSFCont j).mdifferentiableAt hn0
    have hstage_mdiff : MDifferentiableAt (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ))
        (borelApproximationMap h hh s) (SF j (wf j q, y)) :=
      hstage_cont.mdifferentiableAt hn0
    have hprodmap_mdiff : MDifferentiableAt
        ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin d → ℂ)))
        ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) h) (wf j q, y) :=
      (ContMDiff.prodMap contMDiff_id (hemb.isImmersion.contMDiff)).mdifferentiableAt hn0
    have hSW_mdiff : MDifferentiableAt ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
        (𝓘(ℂ, Fin b → ℂ)) (SW j) (wf j q, h y) :=
      (hSWCont j).mdifferentiableAt hn0
    have hkey : mfderiv (𝓘(ℂ, Fin a → ℂ)) (𝓘(ℂ, Fin b → ℂ))
        (borelApproximationMap h hh s) (SF j (wf j q, y))
        (mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin d → ℂ)))
          (𝓘(ℂ, Fin a → ℂ)) (SF j) (wf j q, y) (0, u)) =
        mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ)))
          (𝓘(ℂ, Fin b → ℂ)) (SW j) (wf j q, h y) (0, B u) := by
      have h1 := mfderiv_comp_apply (x := (wf j q, y)) (g := borelApproximationMap h hh s)
        (f := SF j) hstage_mdiff hSF_mdiff (0, u)
      have h2 := mfderiv_comp_apply (x := (wf j q, y)) (g := SW j)
        (f := Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) h)
        hSW_mdiff hprodmap_mdiff (0, u)
      rw [← h1]
      rw [hsec_stage_j]
      rw [h2]
      rw [hprod_eval]
      rfl
    have htvec_mem_f : tvec ∈ f.isImmersion.tangentRange (g q) (by simp) := by
      refine ⟨mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin d → ℂ)))
        (𝓘(ℂ, Fin a → ℂ)) (SF j) (wf j q, y) (0, u), ?_⟩
      rw [← hdiff_stage]
      exact hkey
    have htvec_mem_R : tvec ∈ fR.isImmersion.tangentRange (g q) hn := by
      have hset : tvec ∈ (f.isImmersion.tangentRange (g q) (by simp) :
          Set (TangentSpace (𝓘(ℂ, Fin b → ℂ)) (f (g q)))) := htvec_mem_f
      rw [← htang_eq (g q)] at hset
      exact hset
    have hnormal_tvec : fR.isImmersion.normalClass (g q) hn tvec = 0 :=
      (fR.isImmersion.normalClass_eq_zero_iff (g q) hn tvec).mpr htvec_mem_R
    rw [σ_apply_of_mem i q hi x, σ_apply_of_mem j q hj]
    rw [hAclm_eq]
    have hmap : fR.isImmersion.normalClass (g q) hn
          ((Aclm j q (TauCeti.ComplexProjectiveSpace.ratio i j (prj q) • x)) + tvec) =
        fR.isImmersion.normalClass (g q) hn (Aclm j q (TauCeti.ComplexProjectiveSpace.ratio i j (prj q) • x)) +
          fR.isImmersion.normalClass (g q) hn tvec :=
      map_add (fR.isImmersion.normalClass (g q) hn) _ _
    rw [hmap, hnormal_tvec, add_zero]
  -- ============ 9. Continuity of the frames ============
  let Isrc := (𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))
  have hfbase : ∀ (i : Fin (s + 1)) (q : borelApproximation PUnit.{1} s),
      q ∈ U i → fR (g q) = SW i (wf i q, h y) := by
    intro i q hq
    have hA_i : α i (wf i q) = q := hA i q hq
    have hg_alpha : g (α i (wf i q)) = g q := congrArg g hA_i
    rw [hfR, ← hg_alpha, hC i (wf i q)]
  have hTmap_cont : ∀ i, ContinuousOn
      (fun z : borelApproximation PUnit.{1} s × P =>
        (⟨g z.1, Aclm i z.1 z.2⟩ : TotalSpace (Fin b → ℂ)
          ((fR : borelApproximation F s → borelApproximation W s) *ᵖ
            (TangentSpace (𝓘(ℝ, Fin b → ℂ)))))) (U i ×ˢ univ) := by
    intro i
    exact stageNormalFrames_continuousOn_pullback (e := e) (s := s) (b := b) (r := r)
      fR g (h y) L SW hSWCont wf U hUopen hwfcont Aclm
      (fun i q v => by
        change (mfderiv Isrc (𝓘(ℂ, Fin b → ℂ)) (SW i) (wf i q, h y))
          ((ContinuousLinearMap.inr ℂ (Fin s → ℂ) (Fin e → ℂ)) (L v)) =
            mfderiv Isrc (𝓘(ℂ, Fin b → ℂ)) (SW i) (wf i q, h y) (0, L v)
        rw [ContinuousLinearMap.inr_apply])
      hfbase i
  have hcont : ∀ i, ContinuousOn
      (fun z : borelApproximation PUnit.{1} s × P =>
        (⟨g z.1, σ i z.1 z.2⟩ : TotalSpace P JN.Fiber))
      (U i ×ˢ univ) :=
    stageNormalFrames_continuousOn_normal (a := a) (b := b) (s := s)
      fR hn P JN g Aclm U hTmap_cont σ
      (fun i q hq x => σ_apply_of_mem i q hq x)
  refine ⟨σ, ?_, ?_⟩
  · intro i
    exact hcont i
  · intro i j q hi hj x
    exact hchange i j q hi hj x

end HodgeAtoms
