module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_frames
import Mathlib.Topology.Algebra.Group.Units

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Bundle
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (F : Y → Type) [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [∀ y, TopologicalSpace (F y)] [TopologicalSpace (TotalSpace ℂ F)] [FiberBundle ℂ F]
  [VectorBundle ℂ ℂ F] (ρ : ∀ (t : ℂˣ) (y : Y), F y →L[ℂ] F (t • y))
  (h₁ : ∀ (y : Y) (v : F y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ F) = ⟨y, v⟩)
  (hₘ : ∀ (s t : ℂˣ) (y : Y) (v : F y),
    (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ F) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
  (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ F =>
    (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ F)))

/-- An invariant fibre map on representatives induces a continuous fibre
comparison over the inclusion of stage two. -/
theorem contact_borel_fibres (s : ℕ) (hs : 2 ≤ s)
    (W : Over S) (M : InvertibleSheaf W.left) (eY : ComplexPoint W ≃ₜ borelApproximation Y s)
    (h :
    let Z := generalAnalyticLineBundle W M
    let p := fun (u : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (x : Y) =>
      eY.symm (TauCeti.BalancedProduct.mk ℂˣ u x)
    ∃ e : ∀ u x, F x ≃L[ℂ] Z.Fiber (p u x),
      Continuous (fun v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × TotalSpace ℂ F =>
        (TotalSpace.mk' ℂ (p v.1 v.2.proj) (e v.1 v.2.proj v.2.snd) : TotalSpace ℂ Z.Fiber)) ∧
      ∀ (t : ℂˣ) u x (v : F x),
        (TotalSpace.mk' ℂ (p (t • u) (t • x)) (e (t • u) (t • x) (ρ t x v)) : TotalSpace ℂ Z.Fiber) =
          TotalSpace.mk' ℂ (p u x) (e u x v)) :
    let Z := borelAssociatedLineBundle Y F ρ h₁ hₘ hc 2
    let Z' := generalAnalyticLineBundle W M
    let g := finiteModelInclusion Y 2 s hs ≫ TopCat.ofHom eY.symm.toContinuousMap
    ∃ e : ∀ q, Z.Fiber q ≃L[ℂ] Z'.Fiber (g q),
      Continuous fun v : TotalSpace ℂ Z.Fiber ↦
        (TotalSpace.mk' ℂ (g v.proj) (e v.proj v.snd) : TotalSpace ℂ Z'.Fiber) := by
  intro Z Z' g
  let p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) → Y → ComplexPoint W :=
    fun u x => eY.symm (TauCeti.BalancedProduct.mk ℂˣ u x)
  obtain ⟨e₀, he₀_cont, he₀_inv⟩ := h
  let L : (Fin 3 → ℂ) →L[ℂ] (Fin (s + 1) → ℂ) :=
    Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE (Nat.add_le_add_right hs 1))
  have hL : Function.Injective L :=
    (Function.ExtendByZero.leftInverse_compRightL_continuousLinearMap ℂ ℂ _
      (Fin.castLE_injective _)).injective
  let c : Units.nonZeroSubMul ℂ (Fin 3 → ℂ) → Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
    fun u => ⟨L u.val, (map_ne_zero_iff L hL).2 u.property⟩
  have hc_cont : Continuous c :=
    Continuous.subtype_mk (L.continuous.comp continuous_subtypeVal) _
  have hc_smul : ∀ (t : ℂˣ) (u : Units.nonZeroSubMul ℂ (Fin 3 → ℂ)), c (t • u) = t • c u :=
    fun t u => Subtype.ext (map_smul L (t : ℂ) u.val)
  have hg_mk : ∀ (u : Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) (x : Y),
      g (TauCeti.BalancedProduct.mk ℂˣ u x) = p (c u) x :=
    fun u x => congrArg eY.symm (finiteModelInclusion_mk Y 2 s hs u x)
  let : Setoid (Units.nonZeroSubMul ℂ (Fin 3 → ℂ) × Y) :=
    MulAction.orbitRel ℂˣ (Units.nonZeroSubMul ℂ (Fin 3 → ℂ) × Y)
  let σ (a : Fin 3 × Y) (q : Z.baseSet a) : Units.nonZeroSubMul ℂ (Fin 3 → ℂ) × Y :=
    let r := Quotient.out q.1
    ((stageUnit a.1 r.1)⁻¹ • r.1, (stageUnit a.1 r.1)⁻¹ • r.2)
  have hσ_mk : ∀ (a : Fin 3 × Y) (u : Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) (x : Y)
      (hq : (TauCeti.BalancedProduct.mk ℂˣ u x : borelApproximation Y 2) ∈ Z.baseSet a),
      σ a ⟨TauCeti.BalancedProduct.mk ℂˣ u x, hq⟩ =
        ((stageUnit a.1 u)⁻¹ • u, (stageUnit a.1 u)⁻¹ • x) := by
    intro a u x hq
    obtain ⟨hu, _⟩ := (mem_stage_baseSet F ρ h₁ hₘ hc 2 a u x).1 hq
    let r := Quotient.out (TauCeti.BalancedProduct.mk ℂˣ u x : borelApproximation Y 2)
    have hr : (TauCeti.BalancedProduct.mk ℂˣ r.1 r.2 : borelApproximation Y 2) =
        TauCeti.BalancedProduct.mk ℂˣ u x := Quotient.out_eq _
    obtain ⟨t, ht1, _⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.1 hr
    refine Prod.ext ?_ ?_
    · change (stageUnit a.1 r.1)⁻¹ • r.1 = (stageUnit a.1 u)⁻¹ • u
      rw [← ht1, stageUnit_smul a.1 t u hu, mul_inv_rev, mul_smul, inv_smul_smul]
    · exact stageUnit_inv_smul_eq 2 a.1 r.1 u r.2 x hr hu
  have hσ_mem : ∀ (a : Fin 3 × Y) (q : Z.baseSet a),
      (σ a q).2 ∈ (trivializationAt ℂ F a.2).baseSet := by
    rintro a ⟨q, hq⟩
    induction q using TauCeti.BalancedProduct.ind with
    | _ u x =>
      rw [hσ_mk a u x hq]
      exact ((mem_stage_baseSet F ρ h₁ hₘ hc 2 a u x).1 hq).2
  have hσ_proj : ∀ (a : Fin 3 × Y) (q : Z.baseSet a),
      p (c (σ a q).1) (σ a q).2 = g q.1 := by
    rintro a ⟨q, hq⟩
    induction q using TauCeti.BalancedProduct.ind with
    | _ u x =>
      rw [hσ_mk a u x hq, hc_smul, hg_mk]
      exact congrArg eY.symm
        (TauCeti.BalancedProduct.mk_eq_mk_iff.2 ⟨(stageUnit a.1 u)⁻¹, rfl, rfl⟩)
  have hσ_cont : ∀ (a : Fin 3 × Y), Continuous (σ a) := by
    intro a
    have hqm : Topology.IsQuotientMap
        (Quotient.mk' : Units.nonZeroSubMul ℂ (Fin 3 → ℂ) × Y → borelApproximation Y 2) :=
      isQuotientMap_quotient_mk'
    refine (hqm.restrictPreimage_isOpen (Z.isOpen_baseSet a)).continuous_iff.2 ?_
    have hne : ∀ r : (Quotient.mk' : Units.nonZeroSubMul ℂ (Fin 3 → ℂ) × Y →
        borelApproximation Y 2) ⁻¹' Z.baseSet a, r.1.1.val a.1 ≠ 0 :=
      fun r => ((mem_stage_baseSet F ρ h₁ hₘ hc 2 a r.1.1 r.1.2).1 r.2).1
    have hcoord : Continuous (fun r : (Quotient.mk' : Units.nonZeroSubMul ℂ (Fin 3 → ℂ) × Y →
        borelApproximation Y 2) ⁻¹' Z.baseSet a => r.1.1.val a.1) :=
      (continuous_apply a.1).comp
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))
    have hu_cont : Continuous (fun r : (Quotient.mk' : Units.nonZeroSubMul ℂ (Fin 3 → ℂ) × Y →
        borelApproximation Y 2) ⁻¹' Z.baseSet a => stageUnit a.1 r.1.1) := by
      rw [Units.continuous_iff]
      constructor
      · exact hcoord.congr fun r => (coe_stageUnit a.1 r.1.1 (hne r)).symm
      · refine (hcoord.inv₀ hne).congr fun r => ?_
        rw [Pi.inv_apply, Units.val_inv_eq_inv_val, coe_stageUnit a.1 r.1.1 (hne r)]
    refine (Continuous.prodMk ?_ ?_).congr fun r => (hσ_mk a r.1.1 r.1.2 r.2).symm
    · exact Continuous.subtype_mk
        ((Units.continuous_val.comp hu_cont.inv).smul
          (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))) _
    · exact hu_cont.inv.smul (continuous_snd.comp continuous_subtypeVal)
  let castEquiv {x y : ComplexPoint W} (hxy : x = y) : Z'.Fiber x ≃L[ℂ] Z'.Fiber y :=
    hxy ▸ ContinuousLinearEquiv.refl ℂ (Z'.Fiber x)
  have hcast_mk : ∀ {x y : ComplexPoint W} (hxy : x = y) (v : Z'.Fiber x),
      (TotalSpace.mk' ℂ y (castEquiv hxy v) : TotalSpace ℂ Z'.Fiber) =
        TotalSpace.mk' ℂ x v := by
    rintro x _ rfl v
    rfl
  let Φ (a : Fin 3 × Y) (q : borelApproximation Y 2) (hq : q ∈ Z.baseSet a) :
      ℂ ≃L[ℂ] Z'.Fiber (g q) :=
    (((trivializationAt ℂ F a.2).continuousLinearEquivAt ℂ (σ a ⟨q, hq⟩).2
        (hσ_mem a ⟨q, hq⟩)).symm.trans
      (e₀ (c (σ a ⟨q, hq⟩).1) (σ a ⟨q, hq⟩).2)).trans
      (castEquiv (hσ_proj a ⟨q, hq⟩))
  have hΦ_mk : ∀ (a : Fin 3 × Y) (q : borelApproximation Y 2) (hq : q ∈ Z.baseSet a) (w : ℂ),
      (TotalSpace.mk' ℂ (g q) (Φ a q hq w) : TotalSpace ℂ Z'.Fiber) =
        TotalSpace.mk' ℂ (p (c (σ a ⟨q, hq⟩).1) (σ a ⟨q, hq⟩).2)
          (e₀ (c (σ a ⟨q, hq⟩).1) (σ a ⟨q, hq⟩).2
            ((trivializationAt ℂ F a.2).symmL ℂ (σ a ⟨q, hq⟩).2 w)) := by
    intro a q hq w
    dsimp only [Φ, ContinuousLinearEquiv.trans_apply]
    rw [hcast_mk, Trivialization.continuousLinearEquivAt_symm_apply,
      Trivialization.symmL_apply _ (hσ_mem a ⟨q, hq⟩)]
  have hmk_congr : ∀ {r₁ r₂ : Units.nonZeroSubMul ℂ (Fin 3 → ℂ) × Y} (_ : r₁ = r₂)
      (a : Fin 3 × Y) (w : ℂ),
      (TotalSpace.mk' ℂ (p (c r₁.1) r₁.2)
        (e₀ (c r₁.1) r₁.2 ((trivializationAt ℂ F a.2).symmL ℂ r₁.2 w)) : TotalSpace ℂ Z'.Fiber) =
      TotalSpace.mk' ℂ (p (c r₂.1) r₂.2)
        (e₀ (c r₂.1) r₂.2 ((trivializationAt ℂ F a.2).symmL ℂ r₂.2 w)) := by
    rintro _ _ rfl _ _
    rfl
  have hcancel : ∀ (b : Fin 3 × Y) {u₁ u₂ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)}
      {x₁ x₂ : Y} (_ : u₁ = u₂) (_ : x₁ = x₂)
      (hx₁ : x₁ ∈ (trivializationAt ℂ F b.2).baseSet) (v' : F x₁),
      (TotalSpace.mk' ℂ (p u₂ x₂) (e₀ u₂ x₂ ((trivializationAt ℂ F b.2).symmL ℂ x₂
        ((trivializationAt ℂ F b.2).continuousLinearMapAt ℂ x₁ v'))) : TotalSpace ℂ Z'.Fiber) =
      TotalSpace.mk' ℂ (p u₁ x₁) (e₀ u₁ x₁ v') := by
    rintro b _ _ _ _ rfl rfl hx₁ v'
    rw [(trivializationAt ℂ F b.2).symmL_continuousLinearMapAt hx₁ v']
  have hΦ_compat : ∀ (a b : Fin 3 × Y) (q : borelApproximation Y 2)
      (ha : q ∈ Z.baseSet a) (hb : q ∈ Z.baseSet b) (w : ℂ),
      Φ b q hb (Z.coordChange a b q w) = Φ a q ha w := by
    intro a b q ha hb w
    have hmk : (TotalSpace.mk' ℂ (g q) (Φ b q hb (Z.coordChange a b q w)) : TotalSpace ℂ Z'.Fiber) =
        TotalSpace.mk' ℂ (g q) (Φ a q ha w) := by
      induction q using TauCeti.BalancedProduct.ind with
      | _ u x =>
        obtain ⟨hua, _⟩ := (mem_stage_baseSet F ρ h₁ hₘ hc 2 a u x).1 ha
        obtain ⟨hub, hxb⟩ := (mem_stage_baseSet F ρ h₁ hₘ hc 2 b u x).1 hb
        rw [hΦ_mk b _ hb, hΦ_mk a _ ha, hmk_congr (hσ_mk b u x hb), hmk_congr (hσ_mk a u x ha),
          stage_coordChange F ρ h₁ hₘ hc 2 a b u x w hua hub]
        have hmul : stageUnit a.1 u * (stageUnit b.1 u)⁻¹ * (stageUnit a.1 u)⁻¹ =
            (stageUnit b.1 u)⁻¹ := by
          rw [mul_comm (stageUnit a.1 u), mul_assoc, mul_inv_cancel, mul_one]
        have hru : (stageUnit a.1 u * (stageUnit b.1 u)⁻¹) • c ((stageUnit a.1 u)⁻¹ • u) =
            c ((stageUnit b.1 u)⁻¹ • u) := by
          rw [← hc_smul, ← mul_smul, hmul]
        have hrx : (stageUnit a.1 u * (stageUnit b.1 u)⁻¹) • ((stageUnit a.1 u)⁻¹ • x) =
            (stageUnit b.1 u)⁻¹ • x := by
          rw [← mul_smul, hmul]
        rw [hcancel b hru hrx (hrx.symm ▸ hxb)]
        exact he₀_inv (stageUnit a.1 u * (stageUnit b.1 u)⁻¹)
          (c ((stageUnit a.1 u)⁻¹ • u)) ((stageUnit a.1 u)⁻¹ • x)
          ((trivializationAt ℂ F a.2).symmL ℂ ((stageUnit a.1 u)⁻¹ • x) w)
    exact eq_of_heq (TotalSpace.mk.inj hmk).2
  let e : ∀ q, Z.Fiber q ≃L[ℂ] Z'.Fiber (g q) := fun q => Φ (Z.indexAt q) q (Z.mem_baseSet_at q)
  refine ⟨e, continuous_iff_continuousAt.2 fun v₀ => ?_⟩
  let a := Z.indexAt v₀.proj
  have hv₀ : v₀ ∈ (Z.localTriv a).source :=
    (Z.localTriv a).mem_source.2 (Z.mem_baseSet_at v₀.proj)
  have hcontOn : ContinuousOn
      (fun v : TotalSpace ℂ Z.Fiber =>
        (TotalSpace.mk' ℂ (g v.proj) (e v.proj v.snd) : TotalSpace ℂ Z'.Fiber))
      (Z.localTriv a).source := by
    rw [continuousOn_iff_continuous_domRestrict]
    let toBase : (Z.localTriv a).source → Z.baseSet a :=
      fun v => ⟨v.1.proj, (Z.localTriv a).mem_source.1 v.2⟩
    have htoBase : Continuous toBase :=
      Continuous.subtype_mk
        ((FiberBundle.continuous_proj ℂ Z.Fiber).comp continuous_subtypeVal) _
    let uMap : (Z.localTriv a).source → Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
      fun v => c (σ a (toBase v)).1
    have huMap : Continuous uMap :=
      hc_cont.comp (continuous_fst.comp ((hσ_cont a).comp htoBase))
    let xMap : (Z.localTriv a).source → Y :=
      fun v => (σ a (toBase v)).2
    have hxMap : Continuous xMap :=
      continuous_snd.comp ((hσ_cont a).comp htoBase)
    let wMap : (Z.localTriv a).source → ℂ :=
      fun v => ((Z.localTriv a) v.1).2
    have hwMap : Continuous wMap :=
      continuous_snd.comp ((Z.localTriv a).continuousOn.domRestrict)
    let secMap : (Z.localTriv a).source → TotalSpace ℂ F :=
      fun v => (trivializationAt ℂ F a.2).toOpenPartialHomeomorph.symm (xMap v, wMap v)
    have hsecMap : Continuous secMap :=
      (trivializationAt ℂ F a.2).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (hxMap.prodMk hwMap)
        (fun v => (trivializationAt ℂ F a.2).mem_target.2 (hσ_mem a (toBase v)))
    have hcomp : Continuous (fun v : (Z.localTriv a).source =>
        (TotalSpace.mk' ℂ (p (uMap v) (secMap v).proj)
          (e₀ (uMap v) (secMap v).proj (secMap v).snd) : TotalSpace ℂ Z'.Fiber)) :=
      he₀_cont.comp (huMap.prodMk hsecMap)
    refine hcomp.congr fun v => ?_
    have hsec_eq : secMap v =
        ⟨xMap v, ((trivializationAt ℂ F a.2).continuousLinearEquivAt ℂ (xMap v)
          (hσ_mem a (toBase v))).symm (wMap v)⟩ :=
      (trivializationAt ℂ F a.2).symm_apply_eq_mk_continuousLinearEquivAt_symm
        (xMap v) (hσ_mem a (toBase v)) (wMap v)
    have hsec_mk : ∀ (t : TotalSpace ℂ F) (ht : t =
        ⟨xMap v, ((trivializationAt ℂ F a.2).continuousLinearEquivAt ℂ (xMap v)
          (hσ_mem a (toBase v))).symm (wMap v)⟩),
        (TotalSpace.mk' ℂ (p (uMap v) t.proj) (e₀ (uMap v) t.proj t.snd) : TotalSpace ℂ Z'.Fiber) =
        TotalSpace.mk' ℂ (p (uMap v) (xMap v))
          (e₀ (uMap v) (xMap v)
            (((trivializationAt ℂ F a.2).continuousLinearEquivAt ℂ (xMap v)
              (hσ_mem a (toBase v))).symm (wMap v))) := by
      rintro _ rfl
      rfl
    rw [hsec_mk (secMap v) hsec_eq]
    have hcompat_v : e v.1.proj v.1.snd = Φ a v.1.proj (toBase v).2 (wMap v) := by
      exact (hΦ_compat (Z.indexAt v.1.proj) a v.1.proj (Z.mem_baseSet_at v.1.proj)
        (toBase v).2 v.1.snd).symm
    change _ = (TotalSpace.mk' ℂ (g v.1.proj) (e v.1.proj v.1.snd) : TotalSpace ℂ Z'.Fiber)
    rw [hcompat_v, hΦ_mk a v.1.proj (toBase v).2 (wMap v),
      Trivialization.continuousLinearEquivAt_symm_apply,
      Trivialization.symmL_apply _ (hσ_mem a (toBase v))]
  exact hcontOn.continuousAt ((Z.localTriv a).open_source.mem_nhds hv₀)

end HodgeAtoms
