module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.LocalExactness
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

public section

open CategoryTheory Filter TopologicalSpace Opposite TauCeti Set
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

/-- An open-domain closed form has a global smooth typed extension on a smaller polydisc.
The extension need only be closed on that polydisc. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.globalize_model"]
theorem HodgeAtoms.dolbeaultLocalExactness_globalizeModel
    (n p r : ℕ) (U : Opens (Fin n → ℂ))
    (z : Fin n → ℂ) (hz : z ∈ U)
    (α : ((HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) (Fin n → ℂ) p).X (r + 1)).obj.obj (op U))
    (hα : ((HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) (Fin n → ℂ) p).d (r + 1) (r + 2)).hom.app (op U) α = 0) :
    ∃ (R ρ : Fin n → ℝ)
      (hRU : (univ.pi fun i ↦ Metric.ball (z i) (R i)) ⊆ (U : Set (Fin n → ℂ)))
      (η : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ (p + r + 1)),
      (∀ i, 0 < ρ i ∧ ρ i < R i) ∧
      η.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) p (r + 1) ∧
      (∀ x (hx : x ∈ univ.pi fun i ↦ Metric.ball (z i) (R i)),
        η.val x = α.val.val ⟨x, hRU hx⟩) ∧
      ∀ x ∈ univ.pi fun i ↦ Metric.ball (z i) (R i),
        ((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)).delBar η).val x = 0 := by
  classical
  letI : NormedAddCommGroup ℂ := Complex.instNormedAddCommGroup
  letI : AddCommGroup ℂ := Complex.instNormedAddCommGroup.toAddCommGroup
  letI : Module ℂ ℂ := RCLike.innerProductSpace.toModule
  letI : NormedSpace ℝ ℂ := NormedSpace.complexToReal
  let JU := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U
  -- The sections are Tau Ceti's typed forms on `U`.
  let αU : JU.typeForms (F := ℂ) p (r + 1) := α
  have hαU : JU.delBarType p (r + 1) αU = 0 := by
    have hαdbar : (ofComplexManifold (Fin n → ℂ) U).delBarType (F := ℂ) p (r + 1) α = 0 := by
      have hα' := hα
      dsimp only [HodgeAtoms.dolbeaultSheafComplex] at hα'
      rw [show r + 2 = (r + 1) + 1 by omega] at hα'
      rw [CochainComplex.of_d] at hα'
      change (ofComplexManifold (Fin n → ℂ) U).delBarType (F := ℂ) p (r + 1) α = 0 at hα'
      exact hα'
    exact hαdbar
  -- Put a metric ball around `z` inside `U`; the Pi metric ball is the required polydisc.
  obtain ⟨δ, hδ, hδU⟩ := (Metric.isOpen_iff.mp U.2) z hz
  let R : Fin n → ℝ := fun _ ↦ δ / 2
  let ρ : Fin n → ℝ := fun _ ↦ δ / 4
  have hR : 0 < δ / 2 := by linarith
  have hRδ : δ / 2 ≤ δ := by linarith
  have hRU : (univ.pi fun i ↦ Metric.ball (z i) (R i)) ⊆ (U : Set (Fin n → ℂ)) := by
    intro x hx
    have hxball : x ∈ Metric.ball z (δ / 2) := by
      rw [ball_pi z hR]
      simpa [R] using hx
    exact hδU ((Metric.ball_subset_ball hRδ) hxball)
  have hρR : ∀ i, 0 < ρ i ∧ ρ i < R i := by
    intro i
    simp only [R, ρ]
    constructor <;> linarith
  have hK : IsCompact (Metric.closedBall z (δ / 2)) := isCompact_closedBall z (δ / 2)
  have hKδ : Metric.closedBall z (δ / 2) ⊆ Metric.ball z δ :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨ψ, hψsmooth, hψrange, hψone, hψcompact, hψsupport⟩ :=
    hK.exists_contDiff_cutoff U.2 (hKδ.trans hδU)
  -- Extend the cutoff local form by zero to the whole subtype of the ambient space.
  have hψcd : ContDiff ℝ ∞ ψ := hψsmooth
  let g : (⊤ : Opens (Fin n → ℂ)) → ℝ := fun x ↦ ψ x
  have hg : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ g :=
    hψcd.contMDiff.comp contMDiff_subtypeVal
  have hzero : ∀ x : (⊤ : Opens (Fin n → ℂ)), (x : Fin n → ℂ) ∉ U →
      ∀ᶠ y in 𝓝 x, g y = 0 := by
    intro x hx
    have hxψ : (x : Fin n → ℂ) ∉ tsupport ψ := fun h ↦ hx (hψsupport h)
    filter_upwards [(continuous_subtypeVal.tendsto x).eventually
      (notMem_tsupport_iff_eventuallyEq.1 hxψ)] with y hy
    exact hy
  let ωloc : RoughForm 𝓘(ℝ, Fin n → ℂ) U ℂ (p + r + 1) :=
    fun y : U ↦ g (Opens.inclusion le_top y) • αU.val.val y
  let ωtop : RoughForm 𝓘(ℝ, Fin n → ℂ) (⊤ : Opens (Fin n → ℂ)) ℂ (p + r + 1) :=
    RoughForm.extendByZero (⊤ : Opens (Fin n → ℂ)) ωloc
  have hωtop : IsSmoothForm 𝓘(ℝ, Fin n → ℂ) ∞ ωtop := by
    simpa [ωtop, ωloc] using αU.val.isSmoothForm.extendByZero_smul le_top hg hzero
  let ηtop : SmoothForm 𝓘(ℝ, Fin n → ℂ) (⊤ : Opens (Fin n → ℂ)) ℂ (p + r + 1) :=
    ⟨ωtop, hωtop.mem_smoothBundleForms⟩
  let Jtop := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
    (⊤ : Opens (Fin n → ℂ))
  let u : (Fin n → ℂ) → (⊤ : Opens (Fin n → ℂ)) := fun x ↦ ⟨x, Set.mem_univ x⟩
  have hu : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ u := by
    have hcomp : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
        (Subtype.val ∘ u) := by
      convert (contMDiff_id : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ id) using 1
      funext x
      rfl
    exact (ContMDiff.subtypeVal_comp_iff (⊤ : Opens (Fin n → ℂ)) u).mp hcomp
  have huC : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ u := by
    have hcomp : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
        (Subtype.val ∘ u) := by
      convert (contMDiff_id : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ id) using 1
      funext x
      rfl
    exact (ContMDiff.subtypeVal_comp_iff (⊤ : Opens (Fin n → ℂ)) u).mp hcomp
  have huJ : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) Jtop u :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr (huC.mdifferentiable (by simp))
  let η : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ (p + r + 1) :=
    SmoothForm.mpullback u hu ηtop
  have hαtype : αU.val.IsOfType JU p (r + 1) :=
    (JU.mem_typeForms p (r + 1) _).1 αU.property
  have hinc : IsPseudoholomorphic JU Jtop (Opens.inclusion le_top) := by
    simpa [JU, Jtop] using
      (isPseudoholomorphic_ofComplexManifold_inclusion (E := Fin n → ℂ) le_top)
  have hηtoptype : ηtop.IsOfType Jtop p (r + 1) := by
    apply SmoothForm.isOfType_iff_forall.2
    refine ⟨by omega, fun x ↦ ?_⟩
    change (RoughForm.extendByZero (⊤ : Opens (Fin n → ℂ)) ωloc x).IsOfType
      (Jtop.toEndomorphism x) p (r + 1)
    by_cases hx : (x : Fin n → ℂ) ∈ U
    · let y : U := ⟨x, hx⟩
      have hyx : Opens.inclusion le_top y = x := by
        apply Subtype.ext
        rfl
      rw [← hyx, RoughForm.extendByZero_inclusion le_top ωloc y]
      let f : TangentSpace 𝓘(ℝ, Fin n → ℂ) (Opens.inclusion le_top y) →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin n → ℂ) y :=
        ((Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ))
          (Opens.inclusion le_top y)).trans
            (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) y).symm).toContinuousLinearMap
      let d := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
        (Opens.inclusion le_top) y
      have hderiv (w : TangentSpace 𝓘(ℝ, Fin n → ℂ) y) :
          Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) (Opens.inclusion le_top y)
              (d w) = Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) y w :=
        Manifold.tangentSpaceOpenEquiv_mfderiv_inclusion_apply le_top y w
      have hd_inj : Function.Injective d := by
        intro a b hab
        apply (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) y).injective
        have hab' := congrArg
          (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) (Opens.inclusion le_top y)) hab
        change Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) (Opens.inclusion le_top y)
          (d a) = _ at hab'
        rw [hderiv, hderiv] at hab'
        exact hab'
      have hdf (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) (Opens.inclusion le_top y)) :
          d (f v) = v := by
        apply (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ))
          (Opens.inclusion le_top y)).injective
        calc
          Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) (Opens.inclusion le_top y)
              (d (f v)) = Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) y (f v) :=
            hderiv (f v)
          _ = Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) (Opens.inclusion le_top y) v := by
            change Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) y
                ((Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) y).symm
                  (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ))
                    (Opens.inclusion le_top y) v)) = _
            exact (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) y).apply_symm_apply _
      have hcomm (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) y) :
          d (JU.toEndomorphism y v) =
            Jtop.toEndomorphism (Opens.inclusion le_top y) (d v) :=
        (isPseudoholomorphic_iff.1 hinc y).mfderiv_apply_commute v
      have hf : ∀ v, JU.toEndomorphism y (f v) =
          f (Jtop.toEndomorphism (Opens.inclusion le_top y) v) := by
        intro v
        apply hd_inj
        calc
          d (JU.toEndomorphism y (f v)) =
              Jtop.toEndomorphism (Opens.inclusion le_top y) (d (f v)) := hcomm (f v)
          _ = Jtop.toEndomorphism (Opens.inclusion le_top y) v := by rw [hdf]
          _ = d (f (Jtop.toEndomorphism (Opens.inclusion le_top y) v)) := (hdf _).symm
      have hcomp : (αU.val.val y).compContinuousLinearMap f = αU.val.val y := by
        ext v
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
        congr 1
        funext i
        change (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) y).symm
          (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ))
            (Opens.inclusion le_top y) (v i)) = v i
        have h₁ := Manifold.tangentSpaceOpenEquiv_symm_apply y
          (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ))
            (Opens.inclusion le_top y) (v i))
        have h₂ := Manifold.tangentSpaceOpenEquiv_apply (Opens.inclusion le_top y) (v i)
        exact h₁.trans h₂
      have htyped := (hαtype.apply y).compContinuousLinearMap hf
      change (g (Opens.inclusion le_top y) • αU.val.val y).IsOfType
        (Jtop.toEndomorphism (Opens.inclusion le_top y)) p (r + 1)
      rw [← hcomp]
      exact htyped.smul (g (Opens.inclusion le_top y))
    · rw [RoughForm.extendByZero_apply_of_notMem ωloc hx]
      exact ContinuousAlternatingMap.isOfType_zero_iff.2 (by omega)
  have huDeriv (x : Fin n → ℂ) (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
      mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) u x v = v := by
    have huval : (Subtype.val ∘ u) = id := by
      funext x
      rfl
    rw [← Manifold.mfderiv_subtype_val_comp_apply (U := ⊤) (f := u) v, huval,
      mfderiv_id]
    rfl
  have hψeq : ∀ x (hx : x ∈ univ.pi fun i ↦ Metric.ball (z i) (R i)), ψ x = 1 := by
    intro x hx
    have hxball : x ∈ Metric.ball z (δ / 2) := by
      rw [ball_pi z hR]
      simpa [R] using hx
    have hxclosed : x ∈ Metric.closedBall z (δ / 2) := Metric.ball_subset_closedBall hxball
    have hxinterior : x ∈ interior (ψ ⁻¹' {1}) := hψone hxclosed
    have hmem : x ∈ ψ ⁻¹' ({1} : Set ℝ) := by
      exact (interior_subset : interior (ψ ⁻¹' ({1} : Set ℝ)) ⊆ ψ ⁻¹' ({1} : Set ℝ))
        hxinterior
    change ψ x ∈ ({1} : Set ℝ) at hmem
    exact Set.mem_singleton_iff.mp hmem
  have hηeq : ∀ x (hx : x ∈ univ.pi fun i ↦ Metric.ball (z i) (R i)),
      η.val x = α.val.val ⟨x, hRU hx⟩ := by
    intro x hx
    have hxU := hRU hx
    have hψx := hψeq x hx
    let y : U := ⟨x, hxU⟩
    have huU : (u x : Fin n → ℂ) ∈ U := by simpa [u] using hxU
    have htop : ηtop.val (u x) = αU.val.val y := by
      change RoughForm.extendByZero (⊤ : Opens (Fin n → ℂ)) ωloc (u x) = αU.val.val y
      rw [RoughForm.extendByZero_apply_of_mem ωloc huU]
      change ψ x • αU.val.val y = αU.val.val y
      rw [hψx]
      simp
    ext v
    change (SmoothForm.mpullback u hu ηtop).val x v = α.val.val y v
    simp only [SmoothForm.mpullback_apply, huDeriv, htop]
    have heval' : αU.val.val y = α.val.val y := rfl
    exact congrArg (fun φ ↦ φ v) heval'
  -- The extension agrees with the local form where the cutoff is one.
  obtain ⟨η, hηtype, hηeq, hηclosed⟩ :
      ∃ η : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ (p + r + 1),
        η.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ))
          p (r + 1) ∧
        (∀ x (hx : x ∈ univ.pi fun i ↦ Metric.ball (z i) (R i)),
          η.val x = α.val.val ⟨x, hRU hx⟩) ∧
        ∀ x ∈ univ.pi fun i ↦ Metric.ball (z i) (R i),
          ((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)).delBar η).val x = 0 := by
    refine ⟨η, ?_, ?_, ?_⟩
    · exact hηtoptype.mpullback hu huJ
    · exact hηeq
    · let B := univ.pi fun i ↦ Metric.ball (z i) (R i)
      have hBopen : IsOpen B := by
        dsimp [B]
        exact isOpen_set_pi Set.finite_univ (fun _ _ ↦ Metric.isOpen_ball)
      let V : Opens (Fin n → ℂ) := ⟨B, hBopen⟩
      have hVU : V ≤ U := by
        intro x hx
        exact hRU hx
      let JV := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) V
      let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)
      let iVU : V → U := Opens.inclusion hVU
      let ηV := SmoothForm.mpullback (Subtype.val : V → (Fin n → ℂ))
        contMDiff_subtypeVal η
      let αV := SmoothForm.mpullback iVU (contMDiff_inclusion hVU) αU.val
      have hincVU : IsPseudoholomorphic JV JU iVU := by
        simpa [JU, JV, iVU] using
          (isPseudoholomorphic_ofComplexManifold_inclusion (E := Fin n → ℂ) hVU)
      have hincV : IsPseudoholomorphic JV J (Subtype.val : V → (Fin n → ℂ)) := by
        simpa [JV, J] using
          (isPseudoholomorphic_ofComplexManifold_subtype_val
            (E := Fin n → ℂ) V)
      have hαU' : JU.delBar αU.val = 0 := by
        have hh := congrArg Subtype.val hαU
        simp only [SmoothAlmostComplexStructure.coe_delBarType] at hh
        convert hh using 1 <;> congr 1 <;> omega
      have hαVclosed : JV.delBar αV = 0 := by
        change JV.delBar
          (SmoothForm.mpullback iVU (contMDiff_inclusion hVU) αU.val) = 0
        rw [← SmoothAlmostComplexStructure.mpullback_delBar JV
          (contMDiff_inclusion hVU) hincVU αU.val,
          hαU']
        simp
      have hηV : ηV = αV := by
        ext x v
        have hpoint : η.val x = αU.val.val (iVU x) := by
          let y : U := ⟨x, hRU x.property⟩
          have hηeqx : η.val x = α.val.val y := by
            simpa only [y] using hηeq x x.property
          change η.val x = αU.val.val y at hηeqx
          have hy : y = iVU x := by
            apply Subtype.ext
            rfl
          rw [hy] at hηeqx
          exact hηeqx
        have heta : ηV.val x = η.val x := by
          simpa [ηV] using SmoothForm.coe_mpullback_subtype_val_apply η x
        have halpha : αV.val x = αU.val.val (iVU x) := by
          ext w
          change (SmoothForm.mpullback iVU (contMDiff_inclusion hVU) αU.val).val x w = _
          rw [SmoothForm.mpullback_apply]
          simp [iVU, Manifold.mfderiv_inclusion_apply]
          rfl
        rw [heta, halpha]
        exact congrArg (fun φ ↦ φ v) hpoint
      have hηVclosed : JV.delBar ηV = 0 := by
        rw [hηV, hαVclosed]
      have hηVclosed' :
          SmoothForm.mpullback (Subtype.val : V → (Fin n → ℂ))
              contMDiff_subtypeVal (J.delBar η) = 0 := by
        calc
          _ = JV.delBar ηV :=
            SmoothAlmostComplexStructure.mpullback_delBar JV
              contMDiff_subtypeVal hincV η
          _ = 0 := hηVclosed
      intro x hx
      let xV : V := ⟨x, hx⟩
      have hval := congrArg (fun σ : SmoothForm 𝓘(ℝ, Fin n → ℂ) V ℂ
          (p + r + 2) ↦ σ.val xV) hηVclosed'
      change (J.delBar η).val x = 0
      have hrestrict := SmoothForm.coe_mpullback_subtype_val_apply (J.delBar η) xV
      rw [hrestrict] at hval
      exact hval
  exact ⟨R, ρ, hRU, η, hρR, hηtype, hηeq, hηclosed⟩
