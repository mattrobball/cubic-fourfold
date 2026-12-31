module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import TauCeti.Topology.VectorBundle.EulerClass
import HodgeAtoms.Nodes.«def».iritani.borel_finrank_le.stage_y
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import TauCeti.Topology.VectorBundle.Pullback
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.VectorBundle.Constructions

public noncomputable section

open CategoryTheory Bundle

namespace HodgeAtoms


attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- The complement of the zero section of the pullback of the weight-one line
bundle to a finite Borel model is homeomorphic to the product of the punctured
coordinate space with `Y`, compatibly with the projection to the finite Borel
model. -/
theorem exists_pullbackWeightOne_zeroSectionCompl_homeomorph_proj (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s : ℕ) :
    Nonempty { e : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) ≃ₜ
      (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y) //
      ∀ x, TauCeti.BalancedProduct.mk ℂˣ (e x).1 (e x).2 = x.val.proj } := by
  classical
  have hcoord (a b : Fin (s + 1)) (p : TauCeti.ComplexProjectiveSpace s) (z : ℂ) :
      ((weightOneLineBundle s).coordChange a b p) z =
        TauCeti.ComplexProjectiveSpace.ratio b a p * z := by
    rw [weightOneLineBundle_coordChange]
    simp [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  have hcocycle (p : TauCeti.ComplexProjectiveSpace s) (i k t : Fin (s + 1))
      (hi : p ∈ TauCeti.ComplexProjectiveSpace.affineOpen i)
      (hk : p ∈ TauCeti.ComplexProjectiveSpace.affineOpen k) :
      TauCeti.ComplexProjectiveSpace.ratio i t p *
          TauCeti.ComplexProjectiveSpace.ratio k i p =
        TauCeti.ComplexProjectiveSpace.ratio k t p := by
    obtain ⟨v, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective s p
    have hvi : v.val i ≠ 0 := by
      simpa [TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff] using hi
    have hvk : v.val k ≠ 0 := by
      simpa [TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff] using hk
    simp only [TauCeti.ComplexProjectiveSpace.ratio_mk]
    field_simp
  have haffW : ∀ (w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (y' : Y)
      (k : Fin (s + 1)),
      finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ w y') ∈
        TauCeti.ComplexProjectiveSpace.affineOpen k ↔ w.val k ≠ 0 := by
    intro w y' k
    rw [TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff,
      ratio_finiteModelProjectiveProjection_mk Y s w y' k k]
    by_cases hk : w.val k = 0 <;> simp [hk]
  let xZ : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) →
      Bundle.TotalSpace ℂ (weightOneLineBundle s).Fiber :=
    fun x => ⟨finiteModelProjectiveProjection Y s x.val.proj, x.val.snd⟩
  let sndC : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) → ℂ :=
    fun x => ((weightOneLineBundle s).localTriv
      ((weightOneLineBundle s).indexAt (finiteModelProjectiveProjection Y s x.val.proj))
      (xZ x)).2
  let toVec : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) →
      (Fin (s + 1) → ℂ) :=
    fun x t => TauCeti.ComplexProjectiveSpace.ratio
      ((weightOneLineBundle s).indexAt (finiteModelProjectiveProjection Y s x.val.proj)) t
      (finiteModelProjectiveProjection Y s x.val.proj) / sndC x
  let hYfun : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) → Y :=
    fun x => (borelUnit (sndC x))⁻¹ • borelStageYAt Y s
      ((weightOneLineBundle s).indexAt (finiteModelProjectiveProjection Y s x.val.proj))
      x.val.proj
  have hidxOpen : ∀ x : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)),
      finiteModelProjectiveProjection Y s x.val.proj ∈
        TauCeti.ComplexProjectiveSpace.affineOpen
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj)) := by
    intro x
    rw [← weightOneLineBundle_baseSet]
    exact (weightOneLineBundle s).mem_baseSet_at _
  have hsndC : ∀ x : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)),
      sndC x ≠ 0 := by
    intro x
    have h0 : x.val.snd ≠ 0 := TauCeti.mem_zeroSectionCompl.mp x.property
    change (((weightOneLineBundle s).localTrivAt ((xZ x).proj)) (xZ x)).2 ≠ 0
    rw [VectorBundleCore.localTrivAt_apply]
    exact h0
  have hto_self : ∀ x : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)),
      toVec x ((weightOneLineBundle s).indexAt
        (finiteModelProjectiveProjection Y s x.val.proj)) = 1 / sndC x := by
    intro x
    simp [toVec, TauCeti.ComplexProjectiveSpace.ratio_self_eq_one _ (hidxOpen x)]
  have hto_ne : ∀ x : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)),
      toVec x ≠ 0 := by
    intro x hzero
    exact div_ne_zero one_ne_zero (hsndC x)
      (hto_self x ▸ congrFun hzero _)
  have hchart_coord : ∀ (k : Fin (s + 1))
      (x : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber))),
      (((weightOneLineBundle s).localTriv k) (xZ x)).2 =
        TauCeti.ComplexProjectiveSpace.ratio k
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj))
          (finiteModelProjectiveProjection Y s x.val.proj) * sndC x := by
    intro k x
    let z : ℂ := (xZ x).snd
    have hL : (((weightOneLineBundle s).localTriv k) (xZ x)).2 =
        ((weightOneLineBundle s).coordChange
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj)) k
          (finiteModelProjectiveProjection Y s x.val.proj)) z :=
      congrArg Prod.snd (VectorBundleCore.localTriv_apply
        (Z := weightOneLineBundle s) (i := k) (p := xZ x))
    have hA : sndC x =
        ((weightOneLineBundle s).coordChange
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj))
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj))
          (finiteModelProjectiveProjection Y s x.val.proj)) z :=
      congrArg Prod.snd (VectorBundleCore.localTriv_apply
        (Z := weightOneLineBundle s)
        (i := (weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj)) (p := xZ x))
    rw [hL, hA, hcoord, hcoord,
      TauCeti.ComplexProjectiveSpace.ratio_self_eq_one _ (hidxOpen x)]
    ring
  have haCeq : ∀ (k : Fin (s + 1))
      (x : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber))),
      (((weightOneLineBundle s).localTriv k).pullback
        (finiteModelProjectiveProjection Y s) x.val).2 =
        (((weightOneLineBundle s).localTriv k) (xZ x)).2 := by
    intro k x
    rfl
  have hrat_ne : ∀ (k : Fin (s + 1))
      (x : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber))),
      finiteModelProjectiveProjection Y s x.val.proj ∈
        TauCeti.ComplexProjectiveSpace.affineOpen k →
      TauCeti.ComplexProjectiveSpace.ratio k
        ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj))
        (finiteModelProjectiveProjection Y s x.val.proj) ≠ 0 := by
    intro k x hx
    obtain ⟨v, hv⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective s
      (finiteModelProjectiveProjection Y s x.val.proj)
    have hx' : TauCeti.ComplexProjectiveSpace.mk s v ∈
        TauCeti.ComplexProjectiveSpace.affineOpen k := by simpa [hv] using hx
    have hi' : TauCeti.ComplexProjectiveSpace.mk s v ∈
        TauCeti.ComplexProjectiveSpace.affineOpen
          ((weightOneLineBundle s).indexAt (TauCeti.ComplexProjectiveSpace.mk s v)) := by
      simpa [hv] using hidxOpen x
    have hvk : v.val k ≠ 0 := by
      simpa [TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff] using hx'
    have hvi : v.val ((weightOneLineBundle s).indexAt
        (TauCeti.ComplexProjectiveSpace.mk s v)) ≠ 0 := by
      simpa [TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff] using hi'
    rw [← hv]
    simpa [TauCeti.ComplexProjectiveSpace.ratio_mk] using div_ne_zero hvi hvk
  have hden : ∀ (k : Fin (s + 1))
      (x : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber))),
      finiteModelProjectiveProjection Y s x.val.proj ∈
        TauCeti.ComplexProjectiveSpace.affineOpen k →
      (((weightOneLineBundle s).localTriv k).pullback
        (finiteModelProjectiveProjection Y s) x.val).2 ≠ 0 := by
    intro k x hx
    rw [haCeq, hchart_coord]
    exact mul_ne_zero (hrat_ne k x hx) (hsndC x)
  have hto_eq_chart : ∀ (k : Fin (s + 1))
      (x : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber))),
      finiteModelProjectiveProjection Y s x.val.proj ∈
        TauCeti.ComplexProjectiveSpace.affineOpen k →
      toVec x = fun t => TauCeti.ComplexProjectiveSpace.ratio k t
        (finiteModelProjectiveProjection Y s x.val.proj) /
        (((weightOneLineBundle s).localTriv k).pullback
          (finiteModelProjectiveProjection Y s) x.val).2 := by
    intro k x hx
    ext t
    rw [haCeq, hchart_coord]
    have hmul := hcocycle (finiteModelProjectiveProjection Y s x.val.proj)
      ((weightOneLineBundle s).indexAt
        (finiteModelProjectiveProjection Y s x.val.proj)) k t (hidxOpen x) hx
    rw [div_eq_div_iff (hsndC x) (mul_ne_zero (hrat_ne k x hx) (hsndC x))]
    calc
      TauCeti.ComplexProjectiveSpace.ratio
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj)) t
          (finiteModelProjectiveProjection Y s x.val.proj) *
          (TauCeti.ComplexProjectiveSpace.ratio k
            ((weightOneLineBundle s).indexAt
              (finiteModelProjectiveProjection Y s x.val.proj))
            (finiteModelProjectiveProjection Y s x.val.proj) * sndC x) =
          (TauCeti.ComplexProjectiveSpace.ratio
            ((weightOneLineBundle s).indexAt
              (finiteModelProjectiveProjection Y s x.val.proj)) t
            (finiteModelProjectiveProjection Y s x.val.proj) *
            TauCeti.ComplexProjectiveSpace.ratio k
              ((weightOneLineBundle s).indexAt
                (finiteModelProjectiveProjection Y s x.val.proj))
              (finiteModelProjectiveProjection Y s x.val.proj)) * sndC x := by ring
      _ = TauCeti.ComplexProjectiveSpace.ratio k t
            (finiteModelProjectiveProjection Y s x.val.proj) * sndC x := by
          rw [hmul]
  have hUk_open : ∀ k : Fin (s + 1), IsOpen {x : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) |
      finiteModelProjectiveProjection Y s x.val.proj ∈
        TauCeti.ComplexProjectiveSpace.affineOpen k} := by
    intro k
    exact (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k).preimage
      ((finiteModelProjectiveProjection Y s).continuous.comp
        ((FiberBundle.continuous_proj ℂ _).comp continuous_subtypeVal))
  have haCcont : ∀ k : Fin (s + 1), ContinuousOn
      (fun x : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) =>
        (((weightOneLineBundle s).localTriv k).pullback
          (finiteModelProjectiveProjection Y s) x.val).2)
      {x : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) |
        finiteModelProjectiveProjection Y s x.val.proj ∈
          TauCeti.ComplexProjectiveSpace.affineOpen k} := by
    intro k
    refine continuous_snd.comp_continuousOn
      ((((weightOneLineBundle s).localTriv k).pullback
        (finiteModelProjectiveProjection Y s)).continuousOn_toFun.comp
        continuous_subtypeVal.continuousOn ?_)
    intro x hx
    show finiteModelProjectiveProjection Y s x.val.proj ∈
      TauCeti.ComplexProjectiveSpace.affineOpen k
    exact hx
  have hchartCont : ∀ k : Fin (s + 1), ContinuousOn
      (fun x : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) =>
        fun t => TauCeti.ComplexProjectiveSpace.ratio k t
          (finiteModelProjectiveProjection Y s x.val.proj) /
          (((weightOneLineBundle s).localTriv k).pullback
            (finiteModelProjectiveProjection Y s) x.val).2)
      {x : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) |
        finiteModelProjectiveProjection Y s x.val.proj ∈
          TauCeti.ComplexProjectiveSpace.affineOpen k} := by
    intro k
    refine continuousOn_pi.mpr fun t => ?_
    have hratioOn : ContinuousOn
        (fun x : ↥(TauCeti.zeroSectionCompl ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) =>
          TauCeti.ComplexProjectiveSpace.ratio k t
            (finiteModelProjectiveProjection Y s x.val.proj))
        {x : ↥(TauCeti.zeroSectionCompl ℂ
          (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) |
          finiteModelProjectiveProjection Y s x.val.proj ∈
            TauCeti.ComplexProjectiveSpace.affineOpen k} :=
      (TauCeti.ComplexProjectiveSpace.continuousOn_ratio k t).comp
        ((finiteModelProjectiveProjection Y s).continuous.comp
          ((FiberBundle.continuous_proj ℂ _).comp continuous_subtypeVal)).continuousOn
        fun x hx => hx
    exact hratioOn.div (haCcont k) fun x hx => hden k x hx
  have hYfun_eq : ∀ (k : Fin (s + 1))
      (x : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber))),
      finiteModelProjectiveProjection Y s x.val.proj ∈
        TauCeti.ComplexProjectiveSpace.affineOpen k →
      hYfun x = (borelUnit ((((weightOneLineBundle s).localTriv k).pullback
          (finiteModelProjectiveProjection Y s) x.val).2))⁻¹ •
        borelStageYAt Y s k x.val.proj := by
    intro k x hx
    obtain ⟨⟨v, yv⟩, hrep⟩ := Quotient.exists_rep
      (x.val.proj : TauCeti.BalancedProduct ℂˣ
        (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) Y)
    have hπ : finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v yv) =
        finiteModelProjectiveProjection Y s x.val.proj := congrArg _ hrep
    have hvk : v.val k ≠ 0 := (haffW v yv k).mp (by rw [hπ]; exact hx)
    have hvidx : v.val ((weightOneLineBundle s).indexAt
        (finiteModelProjectiveProjection Y s x.val.proj)) ≠ 0 :=
      (haffW v yv _).mp (by rw [hπ]; exact hidxOpen x)
    have hstagek : borelStageYAt Y s k x.val.proj =
        (borelUnit (v.val k))⁻¹ • yv := by
      rw [← hrep]
      exact borelStageYAt_mk Y s k v yv hvk
    have hstageidx : borelStageYAt Y s
        ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj)) x.val.proj =
        (borelUnit (v.val ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj))))⁻¹ • yv := by
      rw [← hrep]
      exact borelStageYAt_mk Y s _ v yv ((haffW v yv _).mp (by
        have hmem := (weightOneLineBundle s).mem_baseSet_at
          (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v yv))
        rwa [weightOneLineBundle_baseSet] at hmem))
    have hscalar : (((weightOneLineBundle s).localTriv k).pullback
          (finiteModelProjectiveProjection Y s) x.val).2 * v.val k =
        sndC x * v.val ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj)) := by
      rw [haCeq, hchart_coord k x]
      have hratio : TauCeti.ComplexProjectiveSpace.ratio k
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj))
          (finiteModelProjectiveProjection Y s x.val.proj) =
          v.val ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj)) / v.val k := by
        rw [← hπ]
        exact ratio_finiteModelProjectiveProjection_mk Y s v yv k _
      rw [hratio]
      field_simp [hvk]
    have hunit2 : borelUnit (v.val
        ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj))) * borelUnit (sndC x) =
        borelUnit (v.val k) * borelUnit ((((weightOneLineBundle s).localTriv k).pullback
          (finiteModelProjectiveProjection Y s) x.val).2) := by
      apply Units.ext
      simp only [Units.val_mul, borelUnit_val hvidx, borelUnit_val (hsndC x),
        borelUnit_val hvk, borelUnit_val (hden k x hx)]
      rw [mul_comm (v.val ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj))) (sndC x),
        mul_comm (v.val k) ((((weightOneLineBundle s).localTriv k).pullback
          (finiteModelProjectiveProjection Y s) x.val).2)]
      exact hscalar.symm
    show (borelUnit (sndC x))⁻¹ • borelStageYAt Y s
        ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj)) x.val.proj = _
    rw [hstageidx, hstagek, ← mul_smul, ← mul_smul, ← mul_inv_rev, ← mul_inv_rev, hunit2]
  have hYchart : ∀ k : Fin (s + 1), ContinuousOn
      (fun x : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) =>
        (borelUnit ((((weightOneLineBundle s).localTriv k).pullback
          (finiteModelProjectiveProjection Y s) x.val).2))⁻¹ •
        borelStageYAt Y s k x.val.proj)
      {x : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) |
        finiteModelProjectiveProjection Y s x.val.proj ∈
          TauCeti.ComplexProjectiveSpace.affineOpen k} := by
    intro k
    refine ContinuousOn.smul ?_ ?_
    · exact (continuousOn_borelUnit.comp (haCcont k)
        (fun x hx => hden k x hx)).inv
    · exact (continuousOn_borelStageYAt Y s k).comp
        (((FiberBundle.continuous_proj ℂ _).comp continuous_subtypeVal).continuousOn)
        fun x hx => hx
  let F : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) →
      (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y) :=
    fun x => (⟨toVec x, hto_ne x⟩, hYfun x)
  have htoCont : Continuous toVec := by
    rw [continuous_iff_continuousAt]
    intro x
    refine ((hchartCont ((weightOneLineBundle s).indexAt
      (finiteModelProjectiveProjection Y s x.val.proj))).continuousAt
      ((hUk_open _).mem_nhds (hidxOpen x))).congr ?_
    refine Filter.mem_of_superset ((hUk_open _).mem_nhds (hidxOpen x)) ?_
    intro y hy
    exact (hto_eq_chart _ y hy).symm
  have hYcont : Continuous hYfun := by
    rw [continuous_iff_continuousAt]
    intro x
    refine ((hYchart ((weightOneLineBundle s).indexAt
      (finiteModelProjectiveProjection Y s x.val.proj))).continuousAt
      ((hUk_open _).mem_nhds (hidxOpen x))).congr ?_
    refine Filter.mem_of_superset ((hUk_open _).mem_nhds (hidxOpen x)) ?_
    intro y hy
    exact (hYfun_eq _ y hy).symm
  have hFcont : Continuous F :=
    Continuous.prodMk (Topology.IsInducing.subtypeVal.continuous_iff.mpr htoCont) hYcont
  have hex : ∀ w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ), ∃ k, w.val k ≠ 0 := by
    intro w
    by_contra! h
    exact (show w.val ≠ 0 from w.property) (funext h)
  let kOf : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) → Fin (s + 1) :=
    fun w => (hex w).choose
  have hkOf : ∀ w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ), w.val (kOf w) ≠ 0 :=
    fun w => (hex w).choose_spec
  let fromChart : Fin (s + 1) → Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) → Y →
      Bundle.TotalSpace ℂ (weightOneLineBundle s).Fiber :=
    fun k w y' => ((weightOneLineBundle s).localTriv k).toOpenPartialHomeomorph.symm
      ⟨finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ w y'),
        (w.val k)⁻¹⟩
  have hidxW : ∀ (w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (y' : Y),
      w.val ((weightOneLineBundle s).indexAt
        (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ w y'))) ≠ 0 := by
    intro w y'
    have hmem := (weightOneLineBundle s).mem_baseSet_at
      (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ w y'))
    rw [weightOneLineBundle_baseSet] at hmem
    exact (haffW w y' _).mp hmem
  have hfrom_snd : ∀ (k : Fin (s + 1)) (w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (y' : Y), w.val k ≠ 0 →
      fromChart k w y' = fromChart ((weightOneLineBundle s).indexAt
        (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ w y'))) w y' := by
    intro k w y' hk
    unfold fromChart
    rw [VectorBundleCore.localTriv_symm_fst, VectorBundleCore.localTriv_symm_fst]
    ext
    · rfl
    · rw [hcoord, hcoord,
        ratio_finiteModelProjectiveProjection_mk Y s w y'
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ w y'))) k,
        ratio_finiteModelProjectiveProjection_mk Y s w y'
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ w y')))
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ w y')))]
      field_simp [hk, hidxW w y']
      exact HEq.rfl
  have hfrom_mem : ∀ (k : Fin (s + 1)) (w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (y' : Y), w.val k ≠ 0 → (fromChart k w y').snd ≠ 0 := by
    intro k w y' hk
    rw [hfrom_snd k w y' hk]
    unfold fromChart
    rw [VectorBundleCore.localTriv_symm_fst, hcoord,
      TauCeti.ComplexProjectiveSpace.ratio_self_eq_one _
        (by rw [← weightOneLineBundle_baseSet]
            exact (weightOneLineBundle s).mem_baseSet_at _), one_mul]
    exact inv_ne_zero (hidxW w y')
  let G : (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y) →
      ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) :=
    fun q => ⟨⟨TauCeti.BalancedProduct.mk ℂˣ q.1 q.2,
      (fromChart (kOf q.1) q.1 q.2).snd⟩,
      TauCeti.mem_zeroSectionCompl.mpr (hfrom_mem (kOf q.1) q.1 q.2 (hkOf q.1))⟩
  have hsndEq : ∀ (k : Fin (s + 1)) (w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (y' : Y), w.val k ≠ 0 →
      ((((weightOneLineBundle s).localTriv k).pullback
        (finiteModelProjectiveProjection Y s)).toOpenPartialHomeomorph.symm
        ⟨TauCeti.BalancedProduct.mk ℂˣ w y', (w.val k)⁻¹⟩).snd =
        (fromChart k w y').snd := by
    intro k w y' hk
    show (((weightOneLineBundle s).localTriv k).symm
        (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ w y'))
        ((w.val k)⁻¹)) = (fromChart k w y').snd
    rw [VectorBundleCore.localTriv_symm_apply (Z := weightOneLineBundle s) (i := k)
      (show finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ w y') ∈
        ((weightOneLineBundle s).localTriv k).baseSet by
        rw [← VectorBundleCore.baseSet_at, weightOneLineBundle_baseSet]
        exact (haffW w y' k).mpr hk) ((w.val k)⁻¹)]
    unfold fromChart
    rw [VectorBundleCore.localTriv_symm_fst]
  have hGcont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro q0
    have hVkopen : IsOpen {w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) |
        w.val (kOf q0.1) ≠ 0} := by
      have hf : Continuous (fun w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) =>
          w.val (kOf q0.1)) :=
        (@continuous_apply (Fin (s + 1)) (fun _ : Fin (s + 1) => ℂ) _ (kOf q0.1)).comp
          (@continuous_subtypeVal (Fin (s + 1) → ℂ) _
            (fun w => w ∈ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)))
      exact isOpen_ne_fun hf continuous_const
    have hsopen : IsOpen ({w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) |
        w.val (kOf q0.1) ≠ 0} ×ˢ Set.univ) := hVkopen.prod (isOpen_univ : IsOpen (Set.univ : Set Y))
    have hmemq0 : q0 ∈ ({w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) |
        w.val (kOf q0.1) ≠ 0} ×ˢ Set.univ) := ⟨hkOf q0.1, trivial⟩
    refine ContinuousOn.continuousAt ?_ (hsopen.mem_nhds hmemq0)
    rw [continuousOn_iff_continuous_domRestrict]
    have hpairCont : Continuous
        (fun q : ↥({w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) |
            w.val (kOf q0.1) ≠ 0} ×ˢ Set.univ) =>
          (((weightOneLineBundle s).localTriv (kOf q0.1)).pullback
            (finiteModelProjectiveProjection Y s)).toOpenPartialHomeomorph.symm
            ⟨TauCeti.BalancedProduct.mk ℂˣ q.1.1 q.1.2, (q.1.1.val (kOf q0.1))⁻¹⟩) := by
      have hcont : Continuous
          (fun q : ↥({w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) |
              w.val (kOf q0.1) ≠ 0} ×ˢ Set.univ) =>
            (⟨TauCeti.BalancedProduct.mk ℂˣ q.1.1 q.1.2,
              (q.1.1.val (kOf q0.1))⁻¹⟩ : borelApproximation Y s × ℂ)) :=
        Continuous.prodMk
          (isOpenQuotientMap_balancedProductMk.continuous.comp continuous_subtypeVal)
          (((continuous_apply _).comp
            (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))).inv₀
            (fun q => q.2.1))
      refine continuousOn_univ.mp
        ((((weightOneLineBundle s).localTriv (kOf q0.1)).pullback
          (finiteModelProjectiveProjection Y s)).toOpenPartialHomeomorph.continuousOn_invFun.comp
          hcont.continuousOn ?_)
      intro q _
      rw [Bundle.Trivialization.pullback_target]
      exact ⟨(haffW q.1.1 q.1.2 _).mpr q.2.1, trivial⟩
    have hmemE0 : ∀ q : ↥({w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) |
        w.val (kOf q0.1) ≠ 0} ×ˢ Set.univ),
        ((((weightOneLineBundle s).localTriv (kOf q0.1)).pullback
          (finiteModelProjectiveProjection Y s)).toOpenPartialHomeomorph.symm
          ⟨TauCeti.BalancedProduct.mk ℂˣ q.1.1 q.1.2, (q.1.1.val (kOf q0.1))⁻¹⟩) ∈
          TauCeti.zeroSectionCompl ℂ
            (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber) := by
      intro q
      rw [TauCeti.mem_zeroSectionCompl, hsndEq (kOf q0.1) q.1.1 q.1.2 q.2.1]
      exact hfrom_mem _ _ _ q.2.1
    have heq : ({w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) |
        w.val (kOf q0.1) ≠ 0} ×ˢ Set.univ).domRestrict G =
        (fun q : ↥({w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) |
            w.val (kOf q0.1) ≠ 0} ×ˢ Set.univ) =>
          ⟨(((weightOneLineBundle s).localTriv (kOf q0.1)).pullback
            (finiteModelProjectiveProjection Y s)).toOpenPartialHomeomorph.symm
            ⟨TauCeti.BalancedProduct.mk ℂˣ q.1.1 q.1.2, (q.1.1.val (kOf q0.1))⁻¹⟩,
            hmemE0 q⟩) := by
      funext ⟨q, hq⟩
      apply Subtype.ext
      ext
      · rfl
      · change HEq (fromChart (kOf q.1) q.1 q.2).snd
          ((((weightOneLineBundle s).localTriv (kOf q0.1)).pullback
            (finiteModelProjectiveProjection Y s)).toOpenPartialHomeomorph.symm
            ⟨TauCeti.BalancedProduct.mk ℂˣ q.1 q.2, (q.1.val (kOf q0.1))⁻¹⟩).snd
        rw [hsndEq (kOf q0.1) q.1 q.2 hq.1,
          hfrom_snd (kOf q.1) q.1 q.2 (hkOf q.1),
          hfrom_snd (kOf q0.1) q.1 q.2 hq.1]
        exact HEq.rfl
    rw [heq]
    exact Continuous.subtype_mk hpairCont hmemE0
  have hleft : ∀ x : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)),
      G (F x) = x := by
    intro x
    obtain ⟨⟨v, yv⟩, hrep⟩ := Quotient.exists_rep
      (x.val.proj : TauCeti.BalancedProduct ℂˣ
        (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) Y)
    have hπ : finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v yv) =
        finiteModelProjectiveProjection Y s x.val.proj := congrArg _ hrep
    have hvidx : v.val ((weightOneLineBundle s).indexAt
        (finiteModelProjectiveProjection Y s x.val.proj)) ≠ 0 :=
      (haffW v yv _).mp (by rw [hπ]; exact hidxOpen x)
    have hstageidx : borelStageYAt Y s
        ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj)) x.val.proj =
        (borelUnit (v.val ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj))))⁻¹ • yv := by
      rw [← hrep]
      exact borelStageYAt_mk Y s _ v yv ((haffW v yv _).mp (by
        have hmem := (weightOneLineBundle s).mem_baseSet_at
          (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v yv))
        rwa [weightOneLineBundle_baseSet] at hmem))
    have hF1 : (F x).1 = ((borelUnit (v.val
        ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj))))⁻¹ *
        (borelUnit (sndC x))⁻¹) • v := by
      apply Subtype.ext
      funext t
      show toVec x t = (((borelUnit (v.val
        ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj))))⁻¹ *
        (borelUnit (sndC x))⁻¹) • v).val t
      rw [show toVec x t = TauCeti.ComplexProjectiveSpace.ratio
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj)) t
          (finiteModelProjectiveProjection Y s x.val.proj) / sndC x from rfl]
      have hlam : (((borelUnit (v.val
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj))))⁻¹ *
          (borelUnit (sndC x))⁻¹ : ℂˣ) : ℂ) =
          (v.val ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj)))⁻¹ * (sndC x)⁻¹ := by
        simp [Units.val_mul, Units.val_inv_eq_inv_val, borelUnit_val hvidx,
          borelUnit_val (hsndC x)]
      rw [← hπ, ratio_finiteModelProjectiveProjection_mk Y s v yv _ t]
      rw [show (((borelUnit (v.val
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v yv)))))⁻¹ *
          (borelUnit (sndC x))⁻¹) • v).val t =
          (((borelUnit (v.val
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v yv)))))⁻¹ *
          (borelUnit (sndC x))⁻¹ : ℂˣ) : ℂ) * v.val t from rfl]
      have hlam2 : (((borelUnit (v.val
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v yv)))))⁻¹ *
          (borelUnit (sndC x))⁻¹ : ℂˣ) : ℂ) =
          (v.val ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v yv))))⁻¹ *
            (sndC x)⁻¹ := by
        have hvidx2 : v.val ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v yv))) ≠ 0 :=
          (haffW v yv _).mp (by
            have hmem := (weightOneLineBundle s).mem_baseSet_at
              (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v yv))
            rwa [weightOneLineBundle_baseSet] at hmem)
        simp [Units.val_mul, Units.val_inv_eq_inv_val, borelUnit_val hvidx2,
          borelUnit_val (hsndC x)]
      rw [hlam2, div_div, div_eq_mul_inv, mul_inv]
      ring
    have hF2 : (F x).2 = ((borelUnit (v.val
        ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj))))⁻¹ *
        (borelUnit (sndC x))⁻¹) • yv := by
      show (borelUnit (sndC x))⁻¹ • borelStageYAt Y s
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj)) x.val.proj = _
      rw [hstageidx, ← mul_smul,
        mul_comm ((borelUnit (sndC x))⁻¹) ((borelUnit (v.val
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj))))⁻¹)]
    have hmkb : TauCeti.BalancedProduct.mk ℂˣ (F x).1 (F x).2 = x.val.proj := by
      rw [hF1, hF2, ← hrep]
      exact TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨_, rfl, rfl⟩
    have hpt : fromChart (kOf (F x).1) (F x).1 (F x).2 = xZ x := by
      rw [hfrom_snd (kOf (F x).1) (F x).1 (F x).2 (hkOf _), hmkb]
      unfold fromChart
      rw [hmkb]
      have hidxeq : ((F x).1.val ((weightOneLineBundle s).indexAt
          (finiteModelProjectiveProjection Y s x.val.proj)))⁻¹ = sndC x := by
        have h1 : (F x).1.val ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj)) =
            toVec x ((weightOneLineBundle s).indexAt
              (finiteModelProjectiveProjection Y s x.val.proj)) := rfl
        rw [h1, hto_self x, inv_div, div_one]
      rw [hidxeq]
      have hxZ : xZ x = ((weightOneLineBundle s).localTriv
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj))).toOpenPartialHomeomorph.symm
          ⟨finiteModelProjectiveProjection Y s x.val.proj, sndC x⟩ := by
        have hsrc : xZ x ∈ ((weightOneLineBundle s).localTriv
            ((weightOneLineBundle s).indexAt
              (finiteModelProjectiveProjection Y s x.val.proj))).source := by
          rw [VectorBundleCore.mem_localTriv_source, weightOneLineBundle_baseSet]
          exact hidxOpen x
        have hleft' := ((weightOneLineBundle s).localTriv
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s x.val.proj))).toOpenPartialHomeomorph.left_inv hsrc
        exact hleft'.symm
      rw [hxZ]
    apply Subtype.ext
    ext
    · exact hmkb
    · change HEq (fromChart (kOf (F x).1) (F x).1 (F x).2).snd (xZ x).snd
      rw [hpt]
  have hright : ∀ q : (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y), F (G q) = q := by
    intro q
    set idx0 := (weightOneLineBundle s).indexAt
      (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ q.1 q.2)) with hidx0def
    have hidx0 : q.1.val idx0 ≠ 0 := hidxW q.1 q.2
    have hsndCG : sndC (G q) = (q.1.val idx0)⁻¹ := by
      have h1 : xZ (G q) = fromChart (kOf q.1) q.1 q.2 := rfl
      show sndC (G q) = _
      rw [show sndC (G q) = (((weightOneLineBundle s).localTriv idx0) (xZ (G q))).2 from rfl, h1,
        hfrom_snd (kOf q.1) q.1 q.2 (hkOf q.1)]
      unfold fromChart
      have htarget : (⟨finiteModelProjectiveProjection Y s
          (TauCeti.BalancedProduct.mk ℂˣ q.1 q.2), (q.1.val idx0)⁻¹⟩ :
          TauCeti.ComplexProjectiveSpace s × ℂ) ∈
          ((weightOneLineBundle s).localTriv idx0).target := by
        rw [VectorBundleCore.mem_localTriv_target, ← VectorBundleCore.baseSet_at,
          weightOneLineBundle_baseSet]
        exact (haffW q.1 q.2 _).mpr hidx0
      have hrightinv := ((weightOneLineBundle s).localTriv idx0).toOpenPartialHomeomorph.right_inv htarget
      exact congrArg Prod.snd hrightinv
    apply Prod.ext
    · apply Subtype.ext
      funext t
      show toVec (G q) t = q.1.val t
      rw [show toVec (G q) t = TauCeti.ComplexProjectiveSpace.ratio
          ((weightOneLineBundle s).indexAt
            (finiteModelProjectiveProjection Y s (G q).val.proj)) t
          (finiteModelProjectiveProjection Y s (G q).val.proj) / sndC (G q) from rfl]
      change TauCeti.ComplexProjectiveSpace.ratio idx0 t
          (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ q.1 q.2)) /
          sndC (G q) = q.1.val t
      rw [ratio_finiteModelProjectiveProjection_mk Y s q.1 q.2 idx0 t, hsndCG]
      field_simp [hidx0]
    · show hYfun (G q) = q.2
      show (borelUnit (sndC (G q)))⁻¹ • borelStageYAt Y s idx0 (G q).val.proj = q.2
      change (borelUnit (sndC (G q)))⁻¹ • borelStageYAt Y s idx0
        (TauCeti.BalancedProduct.mk ℂˣ q.1 q.2) = q.2
      rw [hsndCG, borelStageYAt_mk Y s idx0 q.1 q.2 hidx0]
      have hunitinv : borelUnit ((q.1.val idx0)⁻¹) = (borelUnit (q.1.val idx0))⁻¹ := by
        apply Units.ext
        simp only [Units.val_inv_eq_inv_val, borelUnit_val (inv_ne_zero hidx0),
          borelUnit_val hidx0]
      rw [hunitinv, inv_inv, ← mul_smul, mul_inv_cancel, one_smul]
  have hproj : ∀ x : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)),
      TauCeti.BalancedProduct.mk ℂˣ (F x).1 (F x).2 = x.val.proj := by
    intro x
    have h := congrArg (fun z : ↥(TauCeti.zeroSectionCompl ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) =>
      z.val.proj) (hleft x)
    exact h
  exact ⟨⟨⟨⟨F, G, hleft, hright⟩, hFcont, hGcont⟩, hproj⟩⟩

/-- The complement of the zero section of the pullback of the weight-one line
bundle to a finite Borel model is homeomorphic to the product of the punctured
coordinate space with `Y`. -/
theorem exists_pullbackWeightOne_zeroSectionCompl_homeomorph (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s : ℕ) :
    Nonempty (↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) ≃ₜ
      (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y)) := by
  obtain ⟨⟨e, _⟩⟩ := exists_pullbackWeightOne_zeroSectionCompl_homeomorph_proj Y s
  exact ⟨e⟩

end HodgeAtoms
