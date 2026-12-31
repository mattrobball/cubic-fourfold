module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Sets.Opens
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.differential.api

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff TauCeti.ComplexManifold

/-- Local exactness of the Dolbeault complex transfers from the model space `E` to a complex
manifold by using holomorphic coordinate charts. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.local_solvability.chart_transport"]
theorem HodgeAtoms.dolbeaultLocalSolvabilityFromModel
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (p r : ℕ) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (U : Opens Y) (y : Y) (hy : y ∈ U)
    (α : ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X (r + 1)).obj.obj (op U))
    (hα : ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).d (r + 1) (r + 2)).hom.app
      (op U) α = 0)
    (hmodel : ∀ (W : Opens E) (z : E) (hz : z ∈ W)
      (γ : ((HodgeAtoms.dolbeaultSheafComplex (E := E) E p).X (r + 1)).obj.obj (op W))
      (hγ : ((HodgeAtoms.dolbeaultSheafComplex (E := E) E p).d (r + 1) (r + 2)).hom.app
        (op W) γ = 0),
      ∃ (W' : Opens E) (hW'W : W' ≤ W), z ∈ W' ∧
        ∃ δ : ((HodgeAtoms.dolbeaultSheafComplex (E := E) E p).X r).obj.obj (op W'),
          ((HodgeAtoms.dolbeaultSheafComplex (E := E) E p).d r (r + 1)).hom.app (op W') δ =
            ((HodgeAtoms.dolbeaultSheafComplex (E := E) E p).X (r + 1)).obj.map
              (homOfLE hW'W).op γ) :
    ∃ (V : Opens Y) (hVU : V ≤ U), y ∈ V ∧
      ∃ β : ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r).obj.obj (op V),
        ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).d r (r + 1)).hom.app (op V) β =
          ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X (r + 1)).obj.map
            (homOfLE hVU).op α := by
  classical
  let c := chartAt E y
  let W : Opens E := ⟨c.target ∩ ⇑c.symm ⁻¹' (U : Set Y),
    c.isOpen_inter_preimage_symm U.isOpen⟩
  have hzW : c y ∈ W := by
    refine ⟨c.map_source (mem_chart_source E y), ?_⟩
    have hleft : c.symm (c y) = y := c.left_inv (mem_chart_source E y)
    show c.symm (c y) ∈ (U : Set Y)
    rw [hleft]
    exact hy
  let a : ↥W → ↥U := fun w => ⟨c.symm w.1, w.2.2⟩
  have haC : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ a := by
    have hω : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (⇑c.symm ∘ Subtype.val) :=
      contMDiffOn_chart_symm.comp_contMDiff contMDiff_subtypeVal (fun w : ↥W => w.2.1)
    have hinf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val ∘ a) := hω.of_le le_top
    exact (ContMDiff.subtypeVal_comp_iff U a).mp hinf
  have haR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ a := by
    have h := ContMDiff.restrictScalars ℝ haC
    rwa [modelWithCornersSelf_restrictScalars] at h
  have haJ : TauCeti.IsPseudoholomorphic
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W)
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥U) a :=
    TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
      (haC.mdifferentiable (by norm_num))
  let αt : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥U).typeForms
      (F := ℂ) p (r + 1) := α
  have hαt : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥U).delBarType
      (F := ℂ) p (r + 1) αt = 0 := by
    have h2 := hα
    rw [HodgeAtoms.dolbeaultSheafComplex_d Y p (r + 1)] at h2
    rw [← HodgeAtoms.dolbeaultSheafDifferential_apply Y p (r + 1) U αt]
    exact h2
  let γt : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W).typeForms
      (F := ℂ) p (r + 1) :=
    TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ) haR haJ p (r + 1) αt
  have hγdef : γt =
      TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ) haR haJ p (r + 1) αt :=
    rfl
  have hγsec : ((HodgeAtoms.dolbeaultSheafComplex (E := E) E p).d (r + 1) (r + 2)).hom.app
        (op W) γt = 0 := by
    have happ := HodgeAtoms.dolbeaultSheafDifferential_apply E p (r + 1) W γt
    have hdel : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W).delBarType
        (F := ℂ) p (r + 1) γt = 0 := by
      rw [hγdef,
        TauCeti.SmoothAlmostComplexStructure.delBarType_mpullbackType
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W) haR haJ p (r + 1) αt,
        hαt, map_zero]
    rw [HodgeAtoms.dolbeaultSheafComplex_d E p (r + 1)]
    exact happ.trans hdel
  obtain ⟨W', hW'W, hzW', δsec, hδsec⟩ := hmodel W (c y) hzW γt hγsec
  let δt : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W').typeForms
      (F := ℂ) p r := δsec
  have hdδ : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W').delBarType
        (F := ℂ) p r δt =
      TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
        (contMDiff_inclusion (I := 𝓘(ℝ, E)) hW'W)
        (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) hW'W)
        p (r + 1) γt := by
    have h2 := hδsec
    rw [HodgeAtoms.dolbeaultSheafComplex_d E p r] at h2
    have happ := HodgeAtoms.dolbeaultSheafDifferential_apply E p r W' δt
    exact happ.symm.trans (h2.trans
      (HodgeAtoms.dolbeaultSheafComplex_map_mpullbackType_inclusion E p (r + 1) W' W hW'W γt))
  let V : Opens Y := ⟨c.source ∩ ⇑c ⁻¹' (W' : Set E), c.isOpen_inter_preimage W'.isOpen⟩
  have hyV : y ∈ V := ⟨mem_chart_source E y, hzW'⟩
  have hVU : V ≤ U := by
    intro x hx
    have hxW : c x ∈ W := hW'W hx.2
    have hmem : c.symm (c x) ∈ (U : Set Y) := hxW.2
    rw [c.left_inv hx.1] at hmem
    exact hmem
  let b : ↥V → ↥W' := fun v => ⟨c v.1, v.2.2⟩
  have hbC : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ b := by
    have hω : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (⇑c ∘ Subtype.val) :=
      contMDiffOn_chart.comp_contMDiff contMDiff_subtypeVal (fun v : ↥V => v.2.1)
    have hinf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val ∘ b) := hω.of_le le_top
    exact (ContMDiff.subtypeVal_comp_iff W' b).mp hinf
  have hbR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ b := by
    have h := ContMDiff.restrictScalars ℝ hbC
    rwa [modelWithCornersSelf_restrictScalars] at h
  have hbJ : TauCeti.IsPseudoholomorphic
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥V)
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W') b :=
    TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr
      (hbC.mdifferentiable (by norm_num))
  let βt : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥V).typeForms
      (F := ℂ) p r :=
    TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ) hbR hbJ p r δt
  refine ⟨V, hVU, hyV, βt, ?_⟩
  have hiR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (TopologicalSpace.Opens.inclusion hW'W) :=
    contMDiff_inclusion (I := 𝓘(ℝ, E)) hW'W
  have hiJ : TauCeti.IsPseudoholomorphic
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W')
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W)
      (TopologicalSpace.Opens.inclusion hW'W) :=
    TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) hW'W
  have hβdef : βt =
      TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ) hbR hbJ p r δt := rfl
  have hfun : a ∘ TopologicalSpace.Opens.inclusion hW'W ∘ b =
      TopologicalSpace.Opens.inclusion hVU := by
    funext v
    apply Subtype.ext
    show c.symm (c v.1) = v.1
    exact c.left_inv v.2.1
  have step1 : TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ) hbR hbJ p (r + 1)
        (TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ) hiR hiJ p (r + 1)
          (TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ) haR haJ p (r + 1) αt)) =
      TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
          (hiR.comp hbR) (hiJ.comp hbJ) p (r + 1)
        (TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ) haR haJ p (r + 1) αt) :=
    (LinearMap.congr_fun
      (TauCeti.SmoothAlmostComplexStructure.mpullbackType_comp hbR hbJ hiR hiJ p (r + 1))
      (TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ) haR haJ p (r + 1) αt)).symm
  have step2 : TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
          (hiR.comp hbR) (hiJ.comp hbJ) p (r + 1)
        (TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ) haR haJ p (r + 1) αt) =
      TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
          (haR.comp (hiR.comp hbR)) (haJ.comp (hiJ.comp hbJ)) p (r + 1) αt :=
    (LinearMap.congr_fun
      (TauCeti.SmoothAlmostComplexStructure.mpullbackType_comp
        (hiR.comp hbR) (hiJ.comp hbJ) haR haJ p (r + 1)) αt).symm
  have step3 : TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
          (haR.comp (hiR.comp hbR)) (haJ.comp (hiJ.comp hbJ)) p (r + 1) αt =
      TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
          (contMDiff_inclusion (I := 𝓘(ℝ, E)) hVU)
          (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) hVU)
          p (r + 1) αt :=
    LinearMap.congr_fun
      (TauCeti.SmoothAlmostComplexStructure.mpullbackType_congr hfun
        (haR.comp (hiR.comp hbR)) (haJ.comp (hiJ.comp hbJ))
        (contMDiff_inclusion (I := 𝓘(ℝ, E)) hVU)
        (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) hVU)
        p (r + 1)) αt
  have hdel : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥V).delBarType
        (F := ℂ) p r βt =
      TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
        (contMDiff_inclusion (I := 𝓘(ℝ, E)) hVU)
        (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) hVU)
        p (r + 1) αt := by
    rw [hβdef,
      TauCeti.SmoothAlmostComplexStructure.delBarType_mpullbackType
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥V) hbR hbJ p r δt,
      hdδ, hγdef]
    exact step1.trans (step2.trans step3)
  have happ := HodgeAtoms.dolbeaultSheafDifferential_apply Y p r V βt
  rw [HodgeAtoms.dolbeaultSheafComplex_d Y p r]
  exact happ.trans (hdel.trans
    (HodgeAtoms.dolbeaultSheafComplex_map_mpullbackType_inclusion Y p (r + 1) V U hVU αt).symm)

end
