module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.def.integral_line_first_chern_class
public import Mathlib.Topology.VectorBundle.Basic
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_line_singular_pullback_of_fiberwise
import Mathlib.Topology.FiberBundle.Constructions

public section

open Bundle CategoryTheory
open scoped Topology

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of the integral first Chern class of the stage-`k` Borel associated line bundle
along the Borel fibre inclusion recovers the ordinary integral first Chern class of `L`. -/
theorem borelAssociatedLineBundle_fibreInclusion_fiberwise
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hρ_one : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (k : ℕ) :
    TopCat.singularCohomologyMap (borelFibreInclusion Y k) 2
        (integralLineFirstChernClass (↥(borelApproximation Y k)) ℂ
          (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont k).Fiber
          (Module.finrank_self ℂ)) =
      integralLineFirstChernClass Y ℂ L (Module.finrank_self ℂ) := by
  set Z := borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont k with hZdef
  set e0sub : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) :=
    ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩ with he0def
  set gmap : C(Y, ↥(borelApproximation Y k)) :=
    ⟨fun y => TauCeti.BalancedProduct.mk ℂˣ e0sub y,
      continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩ with hgdef
  have hg : borelFibreInclusion Y k = TopCat.ofHom gmap := by
    ext y
    show borelFibreInclusion Y k y = TauCeti.BalancedProduct.mk ℂˣ e0sub y
    exact borelFibreInclusion_apply k y
  let uOf : Fin (k + 1) → (Fin (k + 1) → ℂ) → ℂˣ := fun i e =>
    if h : e i ≠ 0 then Units.mk0 (e i) h else 1
  have formula_base : ∀ (a : Fin (k + 1) × Y) (q : borelApproximation Y k),
      q ∈ Z.baseSet a ↔
        (Quotient.out q).1.val a.1 ≠ 0 ∧
          (uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2 ∈
            (trivializationAt ℂ L a.2).baseSet := by
    intro a q
    rw [hZdef]
    dsimp [borelAssociatedLineBundle, uOf]
    conv_lhs => rw [← Quotient.out_eq q]
    exact Iff.rfl
  have formula_coord : ∀ (a b : Fin (k + 1) × Y) (q : borelApproximation Y k)
      (ha : (Quotient.out q).1.val a.1 ≠ 0) (hb : (Quotient.out q).1.val b.1 ≠ 0),
      Z.coordChange a b q =
        (trivializationAt ℂ L b.2).continuousLinearMapAt ℂ
            ((uOf a.1 (Quotient.out q).1.val * (uOf b.1 (Quotient.out q).1.val)⁻¹) •
              ((uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2))
          ∘L ρ (uOf a.1 (Quotient.out q).1.val * (uOf b.1 (Quotient.out q).1.val)⁻¹)
              ((uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2)
          ∘L (trivializationAt ℂ L a.2).symmL ℂ
              ((uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2) := by
    intro a b q ha hb
    apply ContinuousLinearMap.ext
    intro v
    rw [hZdef]
    dsimp [borelAssociatedLineBundle, uOf]
    conv_lhs => rw [← Quotient.out_eq q]
    rw [Quotient.lift_mk]
    simp [ha, hb]
  letI : MulAction ℂˣ ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) :=
    SubMulAction.mulAction (Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))
  letI : MulAction ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y) := Prod.mulAction
  have horbit : ∀ y : Y, ∃ t : ℂˣ, t • e0sub = (Quotient.out (gmap y)).1 ∧
      t • y = (Quotient.out (gmap y)).2 := by
    intro y
    have hrel : (MulAction.orbitRel ℂˣ
        (↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y))
        (Quotient.out (gmap y)) (e0sub, y) :=
      Quotient.exact ((Quotient.out_eq (gmap y)).trans rfl)
    obtain ⟨t, ht⟩ := MulAction.orbitRel_apply.mp hrel
    exact ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
  have hval : ∀ (y : Y) (t : ℂˣ), t • e0sub = (Quotient.out (gmap y)).1 →
      (Quotient.out (gmap y)).1.val (0 : Fin (k + 1)) = (t : ℂ) := by
    intro y t ht
    rw [← ht]
    show ((t • e0sub).val (0 : Fin (k + 1))) = (t : ℂ)
    simp [he0def, Units.smul_def]
  have hu : ∀ (y : Y) (t : ℂˣ), t • e0sub = (Quotient.out (gmap y)).1 →
      t • y = (Quotient.out (gmap y)).2 →
      uOf 0 (Quotient.out (gmap y)).1.val = t ∧
        (uOf 0 (Quotient.out (gmap y)).1.val)⁻¹ • (Quotient.out (gmap y)).2 = y := by
    intro y t ht1 ht2
    have hv := hval y t ht1
    have hne : (Quotient.out (gmap y)).1.val (0 : Fin (k + 1)) ≠ 0 := by
      rw [hv]; exact Units.ne_zero t
    have hu0 : uOf 0 (Quotient.out (gmap y)).1.val = t := by
      show (if h : (Quotient.out (gmap y)).1.val 0 ≠ 0 then
        Units.mk0 ((Quotient.out (gmap y)).1.val 0) h else 1) = t
      rw [dif_pos hne]
      exact Units.ext hv
    refine ⟨hu0, ?_⟩
    rw [hu0, ← ht2, ← mul_smul, inv_mul_cancel, one_smul]
  have hmem_g : ∀ (y y0 : Y), gmap y ∈ Z.baseSet (0, y0) ↔
      y ∈ (trivializationAt ℂ L y0).baseSet := by
    intro y y0
    obtain ⟨t, ht1, ht2⟩ := horbit y
    obtain ⟨hu0, hpt⟩ := hu y t ht1 ht2
    rw [formula_base (0, y0) (gmap y)]
    constructor
    · rintro ⟨-, h2⟩
      rwa [hpt] at h2
    · intro h2
      refine ⟨?_, ?_⟩
      · rw [hval y t ht1]; exact Units.ne_zero t
      · rwa [hpt]
  have hcoord_g : ∀ (y y0 : Y) (z : ℂ),
      Z.coordChange (0, y) (0, y0) (gmap y) z =
        (trivializationAt ℂ L y0).continuousLinearMapAt ℂ ((1 : ℂˣ) • y)
          (ρ 1 y ((trivializationAt ℂ L y).symmL ℂ y z)) := by
    intro y y0 z
    obtain ⟨t, ht1, ht2⟩ := horbit y
    obtain ⟨hu0, hpt⟩ := hu y t ht1 ht2
    have ha : (Quotient.out (gmap y)).1.val (0 : Fin (k + 1)) ≠ 0 := by
      rw [hval y t ht1]; exact Units.ne_zero t
    rw [formula_coord (0, y) (0, y0) (gmap y) ha ha]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hpt, hu0, mul_inv_cancel]
  let e : ∀ y : Y, L y ≃L[ℂ] ((gmap : Y → ↥(borelApproximation Y k)) *ᵖ Z.Fiber) y :=
    fun y =>
      ((trivializationAt ℂ L y).continuousLinearEquivAt ℂ y
        (mem_baseSet_trivializationAt ℂ L y)).trans
        (((Z.localTriv (0, y)).continuousLinearEquivAt ℂ (gmap y)
          (by rw [← VectorBundleCore.baseSet_at]; exact (hmem_g y y).2 (mem_baseSet_trivializationAt ℂ L y))).symm)
  have hΨ : ∀ (v0 v : TotalSpace ℂ L),
      v.proj ∈ (trivializationAt ℂ L v0.proj).baseSet →
      (Z.localTriv (0, v0.proj)) ⟨gmap v.proj, e v.proj v.snd⟩ =
        ⟨gmap v.proj, ((trivializationAt ℂ L v0.proj) v).2⟩ := by
    intro v0 v hv
    have hmem_a : gmap v.proj ∈ (Z.localTriv (0, v.proj)).baseSet := by
      rw [← VectorBundleCore.baseSet_at]
      exact (hmem_g v.proj v.proj).2 (mem_baseSet_trivializationAt ℂ L _)
    have hmem_b : gmap v.proj ∈ (Z.localTriv (0, v0.proj)).baseSet := by
      rw [← VectorBundleCore.baseSet_at]
      exact (hmem_g v.proj v0.proj).2 hv
    have he_pt : e v.proj v.snd =
        Z.coordChange (0, v.proj) (Z.indexAt (gmap v.proj)) (gmap v.proj)
          ((trivializationAt ℂ L v.proj).continuousLinearMapAt ℂ v.proj v.snd) := by
      have h1 : e v.proj v.snd = (Z.localTriv (0, v.proj)).symm (gmap v.proj)
          ((trivializationAt ℂ L v.proj).continuousLinearEquivAt ℂ v.proj
            (mem_baseSet_trivializationAt ℂ L _) v.snd) := by
        show (((trivializationAt ℂ L v.proj).continuousLinearEquivAt ℂ v.proj
            (mem_baseSet_trivializationAt ℂ L _)).trans
          ((Z.localTriv (0, v.proj)).continuousLinearEquivAt ℂ (gmap v.proj)
            hmem_a).symm) v.snd = _
        rw [ContinuousLinearEquiv.trans_apply,
          Bundle.Trivialization.continuousLinearEquivAt_symm_apply]
      rw [h1, VectorBundleCore.localTriv_symm_apply _ _ hmem_a]
      congr 1
      rw [(trivializationAt ℂ L v.proj).continuousLinearMapAt_apply_of_mem _
        (mem_baseSet_trivializationAt ℂ L _)]
      exact congrFun (Bundle.Trivialization.continuousLinearEquivAt_apply ℂ
        (trivializationAt ℂ L v.proj) v.proj
        (mem_baseSet_trivializationAt ℂ L _)) v.snd
    refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
    simp only [VectorBundleCore.localTriv_apply, he_pt]
    rw [Z.coordChange_comp (0, v.proj) (Z.indexAt (gmap v.proj)) (0, v0.proj) (gmap v.proj)
      ⟨⟨(hmem_g v.proj v.proj).2 (mem_baseSet_trivializationAt ℂ L _),
        Z.mem_baseSet_at _⟩, (hmem_g v.proj v0.proj).2 hv⟩]
    rw [hcoord_g v.proj v0.proj,
      (trivializationAt ℂ L v.proj).symmL_continuousLinearMapAt
        (mem_baseSet_trivializationAt ℂ L _)]
    have hmem1 : ((1 : ℂˣ) • v.proj) ∈ (trivializationAt ℂ L v0.proj).baseSet := by
      simpa using hv
    rw [(trivializationAt ℂ L v0.proj).continuousLinearMapAt_apply_of_mem _ hmem1,
      hρ_one v.proj v.snd]
  have hcont2 : Continuous (fun v : TotalSpace ℂ L =>
      (⟨gmap v.proj, e v.proj v.snd⟩ : TotalSpace ℂ Z.Fiber)) := by
    rw [continuous_iff_continuousAt]
    intro v0
    have hev : ∀ᶠ v in 𝓝 v0, v.proj ∈ (trivializationAt ℂ L v0.proj).baseSet := by
      have h1 : ∀ᶠ y in 𝓝 v0.proj, y ∈ (trivializationAt ℂ L v0.proj).baseSet :=
        (trivializationAt ℂ L v0.proj).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt ℂ L _)
      exact ((FiberBundle.continuous_proj ℂ L).tendsto v0).eventually h1
    have hEq : (fun v => (⟨gmap v.proj, e v.proj v.snd⟩ : TotalSpace ℂ Z.Fiber))
        =ᶠ[𝓝 v0]
        fun v => (⟨gmap v.proj, (Z.localTriv (0, v0.proj)).symm (gmap v.proj)
          (((trivializationAt ℂ L v0.proj) v).2)⟩ : TotalSpace ℂ Z.Fiber) := by
      filter_upwards [hev] with v hv
      have hmem_b : gmap v.proj ∈ (Z.localTriv (0, v0.proj)).baseSet := by
        rw [← VectorBundleCore.baseSet_at]
        exact (hmem_g v.proj v0.proj).2 hv
      have hsrc : ∀ w : Z.Fiber (gmap v.proj),
          (⟨gmap v.proj, w⟩ : TotalSpace ℂ Z.Fiber) ∈
            (Z.localTriv (0, v0.proj)).source := by
        intro w
        rw [(Z.localTriv (0, v0.proj)).mem_source]
        exact hmem_b
      apply (Z.localTriv (0, v0.proj)).injOn (hsrc _) (hsrc _)
      exact (hΨ v0 v hv).trans
        ((Z.localTriv (0, v0.proj)).apply_mk_symm hmem_b _).symm
    have hΨcont : ContinuousAt (fun v : TotalSpace ℂ L =>
        (gmap v.proj, ((trivializationAt ℂ L v0.proj) v).2)) v0 := by
      refine ContinuousAt.prodMk ?_ ?_
      · exact gmap.continuous.continuousAt.comp (FiberBundle.continuous_proj ℂ L).continuousAt
      · have hmemsrc : v0 ∈ (trivializationAt ℂ L v0.proj).source := by
          rw [(trivializationAt ℂ L v0.proj).mem_source]
          exact mem_baseSet_trivializationAt ℂ L _
        exact continuous_snd.continuousAt.comp
          (((trivializationAt ℂ L v0.proj).continuousOn.continuousAt
            ((trivializationAt ℂ L v0.proj).open_source.mem_nhds hmemsrc)).comp
            continuousAt_id)
    have hgoalcont : ContinuousAt (fun v => (⟨gmap v.proj,
        (Z.localTriv (0, v0.proj)).symm (gmap v.proj)
          (((trivializationAt ℂ L v0.proj) v).2)⟩ : TotalSpace ℂ Z.Fiber)) v0 := by
      have hmemtarget : (gmap v0.proj, ((trivializationAt ℂ L v0.proj) v0).2) ∈
          (Z.localTriv (0, v0.proj)).baseSet ×ˢ Set.univ := by
        refine ⟨?_, Set.mem_univ _⟩
        rw [← VectorBundleCore.baseSet_at]
        exact (hmem_g v0.proj v0.proj).2 (mem_baseSet_trivializationAt ℂ L _)
      have hcontOn := (Z.localTriv (0, v0.proj)).continuousOn_symm.continuousAt
        (((Z.localTriv (0, v0.proj)).open_baseSet.prod isOpen_univ).mem_nhds hmemtarget)
      exact ContinuousAt.comp (f := fun v : TotalSpace ℂ L =>
        (gmap v.proj, ((trivializationAt ℂ L v0.proj) v).2)) hcontOn hΨcont
    exact hgoalcont.congr hEq.symm
  have hcont : Continuous (fun v : TotalSpace ℂ L =>
      TotalSpace.mk' ℂ v.proj (e v.proj v.snd)) := by
    rw [(inducing_pullbackTotalSpaceEmbedding ℂ Z.Fiber (gmap : Y →
      ↥(borelApproximation Y k))).continuous_iff]
    exact (FiberBundle.continuous_proj ℂ L).prodMk hcont2
  rw [hg]
  have key : ∀ {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (g : C(T, S))
      {E : S → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
      [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
      [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
      {E' : T → Type} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)]
      [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (Bundle.TotalSpace ℂ E')]
      [FiberBundle ℂ E'] [VectorBundle ℂ ℂ E']
      {e : ∀ x, E' x ≃L[ℂ] ((g : T → S) *ᵖ E) x}
      (hcont' : Continuous (fun v : Bundle.TotalSpace ℂ E' =>
        Bundle.TotalSpace.mk' ℂ v.proj (e v.proj v.snd))),
      TopCat.singularCohomologyMap (TopCat.ofHom g) 2
          (integralLineFirstChernClass S ℂ E (Module.finrank_self ℂ)) =
        integralLineFirstChernClass T ℂ E' (Module.finrank_self ℂ) := by
    intro S T _ _ g E _ _ _ _ _ _ E' _ _ _ _ _ _ e hcont'
    have hS : integralLineFirstChernClass S ℂ E (Module.finrank_self ℂ) =
        singularCohomologyULiftEquiv ℤ (TopCat.of S) 2 (TauCeti.firstChernClass ℂ E) := by
      letI : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
      letI (t : S) : Module ℝ (E t) := Module.restrictScalars ℝ ℂ (E t)
      letI : IsScalarTower ℝ ℂ ℂ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      letI (t : S) : IsScalarTower ℝ ℂ (E t) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      rw [integralLineFirstChernClass_eq S ℂ E (Module.finrank_self ℂ),
        ← TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ)]
    rw [hS]
    exact integralLineFirstChernClass_singularMap_pullback_of_fiberwise hcont'
  exact key (E := Z.Fiber) (E' := L) (e := e) gmap hcont

end HodgeAtoms
