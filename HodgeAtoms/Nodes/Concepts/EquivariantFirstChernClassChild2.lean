module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Topology.Algebra.Group.Units
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation

/-!
# The Borel line bundle `E_k ×_T L`

The complex line bundle `E_k ×_T L = ((ℂ^(k+1) ∖ {0}) × L) / ℂˣ` over the finite Borel model
`E_k ×_T Y`, as a vector bundle core with model fibre `ℂ`.
-/

@[expose] public noncomputable section

open Bundle

namespace HodgeAtoms

/-- For `T = ℂˣ` acting continuously on `Y` and a `T`-equivariant complex line bundle `L → Y`
(lifted action `ρ`, fibrewise complex linear, continuous on the total space), the complex line
bundle `E_k ×_T L = ((ℂ^(k+1) ∖ {0}) × L) / ℂˣ → E_k ×_T Y` (diagonal action). Over the chart
`{[e, y] : e_i ≠ 0, e_i⁻¹ • y ∈ U}` it is trivialized through the representative
`(e_i⁻¹ e, e_i⁻¹ y)` and a trivialization of `L` over `U`; transition maps are induced by the
lifted action of `e_i / e_j`. -/
@[blueprint "change.9f4d7147d644743e26d240dd"]
def borelAssociatedLineBundle (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hρ_one : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (k : ℕ) :
    VectorBundleCore ℂ (borelApproximation Y k) ℂ (Fin (k + 1) × Y) :=
  letI : MulAction ℂˣ ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) :=
    SubMulAction.mulAction (Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))
  letI : MulAction ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y) := Prod.mulAction
  letI : Setoid (↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y) :=
    MulAction.orbitRel ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y)
  let uAt : Fin (k + 1) → ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) → ℂˣ := fun i e =>
    if h : e.val i ≠ 0 then Units.mk0 (e.val i) h else 1
  have huAt_smul : ∀ (i : Fin (k + 1)) (t : ℂˣ)
      (e : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))),
      e.val i ≠ 0 → uAt i (t • e) = t * uAt i e := by
    intro i t e he
    have hte : (t : ℂ) * e.val i ≠ 0 := mul_ne_zero (Units.ne_zero t) he
    ext
    simp [uAt, he, hte, Units.smul_def]
  have hne_smul : ∀ (i : Fin (k + 1)) (t : ℂˣ)
      (e : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))),
      (t • e).val i ≠ 0 ↔ e.val i ≠ 0 := by
    intro i t e
    change (t : ℂ) * e.val i ≠ 0 ↔ e.val i ≠ 0
    exact ⟨fun h he => h (by simp [he]), fun he => mul_ne_zero (Units.ne_zero t) he⟩
  have hy_smul : ∀ (i : Fin (k + 1)) (t : ℂˣ)
      (e : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))) (y : Y),
      e.val i ≠ 0 → (uAt i (t • e))⁻¹ • (t • y) = (uAt i e)⁻¹ • y := by
    intro i t e y he
    rw [huAt_smul i t e he, mul_inv_rev, mul_smul, inv_smul_smul]
  have hratio_smul : ∀ (i j : Fin (k + 1)) (t : ℂˣ)
      (e : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))),
      e.val i ≠ 0 → e.val j ≠ 0 →
      uAt i (t • e) * (uAt j (t • e))⁻¹ = uAt i e * (uAt j e)⁻¹ := by
    intro i j t e hi hj
    rw [huAt_smul i t e hi, huAt_smul j t e hj, mul_inv_rev,
      mul_comm t (uAt i e), mul_comm (uAt j e)⁻¹ t⁻¹, mul_assoc (uAt i e),
      ← mul_assoc t t⁻¹, mul_inv_cancel, one_mul]
  have hcoord_cont : ∀ i : Fin (k + 1),
      Continuous (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y => p.1.val i) := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have huAt_contOn : ∀ i : Fin (k + 1),
      ContinuousOn (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y => uAt i p.1)
        {p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y | p.1.val i ≠ 0} := by
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    rw [Units.continuous_iff]
    constructor
    · refine ((hcoord_cont i).comp continuous_subtype_val).congr fun x => ?_
      have hx : x.1.1.val i ≠ 0 := x.2
      simp [uAt, hx]
    · refine (((hcoord_cont i).comp continuous_subtype_val).inv₀ fun x => x.2).congr fun x => ?_
      have hx : x.1.1.val i ≠ 0 := x.2
      simp [uAt, hx]
  let basePred : Fin (k + 1) × Y → ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y → Prop :=
    fun a p => p.1.val a.1 ≠ 0 ∧ (uAt a.1 p.1)⁻¹ • p.2 ∈ (trivializationAt ℂ L a.2).baseSet
  have hbasePred_resp : ∀ (a : Fin (k + 1) × Y)
      (p₁ p₂ : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y),
      (MulAction.orbitRel ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y)) p₁ p₂ →
      basePred a p₁ = basePred a p₂ := by
    intro a p₁ p₂ hrel
    rcases p₁ with ⟨e₁, y₁⟩
    rcases p₂ with ⟨e₂, y₂⟩
    obtain ⟨t, ht1, ht2⟩ : ∃ t : ℂˣ, t • e₂ = e₁ ∧ t • y₂ = y₁ := by
      obtain ⟨t, ht⟩ := MulAction.orbitRel_apply.mp hrel
      exact ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
    subst ht1; subst ht2
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      have he : e₂.val a.1 ≠ 0 := (hne_smul a.1 t e₂).mp h1
      exact ⟨he, by rwa [hy_smul a.1 t e₂ y₂ he] at h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hne_smul a.1 t e₂).mpr h1, by rwa [hy_smul a.1 t e₂ y₂ h1]⟩
  let baseSet : Fin (k + 1) × Y → Set (borelApproximation Y k) := fun a =>
    {q | Quotient.liftOn q (basePred a) (hbasePred_resp a)}
  have hisOpen_baseSet : ∀ a, IsOpen (baseSet a) := by
    intro a
    apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
    have hpre : (Quotient.mk' ⁻¹' baseSet a :
          Set (↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y)) =
        {p | p.1.val a.1 ≠ 0} ∩
          (fun p => (uAt a.1 p.1)⁻¹ • p.2) ⁻¹' (trivializationAt ℂ L a.2).baseSet := rfl
    rw [hpre]
    have hs : IsOpen {p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y | p.1.val a.1 ≠ 0} :=
      isOpen_ne.preimage (hcoord_cont a.1)
    have hcont : ContinuousOn (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y =>
          (uAt a.1 p.1)⁻¹ • p.2)
        {p | p.1.val a.1 ≠ 0} :=
      (huAt_contOn a.1).inv.smul continuousOn_snd
    exact hcont.isOpen_inter_preimage hs (trivializationAt ℂ L a.2).open_baseSet
  let coordChangeRaw : Fin (k + 1) × Y → Fin (k + 1) × Y →
      ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y → ℂ →L[ℂ] ℂ := fun a b p =>
    if p.1.val a.1 ≠ 0 ∧ p.1.val b.1 ≠ 0 then
      (trivializationAt ℂ L b.2).continuousLinearMapAt ℂ
          ((uAt a.1 p.1 * (uAt b.1 p.1)⁻¹) • (uAt a.1 p.1)⁻¹ • p.2)
        ∘L ρ (uAt a.1 p.1 * (uAt b.1 p.1)⁻¹) ((uAt a.1 p.1)⁻¹ • p.2)
        ∘L (trivializationAt ℂ L a.2).symmL ℂ ((uAt a.1 p.1)⁻¹ • p.2)
    else 0
  have hcoordChangeRaw_resp : ∀ (a b : Fin (k + 1) × Y)
      (p₁ p₂ : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y),
      (MulAction.orbitRel ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y)) p₁ p₂ →
      coordChangeRaw a b p₁ = coordChangeRaw a b p₂ := by
    intro a b p₁ p₂ hrel
    rcases p₁ with ⟨e₁, y₁⟩
    rcases p₂ with ⟨e₂, y₂⟩
    obtain ⟨t, ht1, ht2⟩ : ∃ t : ℂˣ, t • e₂ = e₁ ∧ t • y₂ = y₁ := by
      obtain ⟨t, ht⟩ := MulAction.orbitRel_apply.mp hrel
      exact ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
    subst ht1; subst ht2
    by_cases h : e₂.val a.1 ≠ 0 ∧ e₂.val b.1 ≠ 0
    · have ht : (t • e₂).val a.1 ≠ 0 ∧ (t • e₂).val b.1 ≠ 0 :=
        ⟨(hne_smul a.1 t e₂).mpr h.1, (hne_smul b.1 t e₂).mpr h.2⟩
      dsimp only [coordChangeRaw]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true h),
        hratio_smul a.1 b.1 t e₂ h.1 h.2, hy_smul a.1 t e₂ y₂ h.1]
    · have ht : ¬ ((t • e₂).val a.1 ≠ 0 ∧ (t • e₂).val b.1 ≠ 0) := fun h' =>
        h ⟨(hne_smul a.1 t e₂).mp h'.1, (hne_smul b.1 t e₂).mp h'.2⟩
      dsimp only [coordChangeRaw]
      rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false h)]
  let coordChange : Fin (k + 1) × Y → Fin (k + 1) × Y → borelApproximation Y k → ℂ →L[ℂ] ℂ :=
    fun a b => Quotient.lift (coordChangeRaw a b) (hcoordChangeRaw_resp a b)
  let indexAt : borelApproximation Y k → Fin (k + 1) × Y := fun q =>
    let p := Quotient.out q
    let i := Classical.epsilon (fun i => p.1.val i ≠ 0)
    (i, (uAt i p.1)⁻¹ • p.2)
  have hmem_baseSet_at : ∀ q, q ∈ baseSet (indexAt q) := by
    intro q
    let p := Quotient.out q
    have hex : ∃ i : Fin (k + 1), p.1.val i ≠ 0 := by
      by_contra h
      push Not at h
      exact p.1.property (funext h)
    have hi : p.1.val (Classical.epsilon (fun i => p.1.val i ≠ 0)) ≠ 0 :=
      Classical.epsilon_spec hex
    have hmem : Quotient.mk' p ∈ baseSet (indexAt q) :=
      ⟨hi, mem_baseSet_trivializationAt ℂ L _⟩
    rwa [show Quotient.mk' p = q from Quotient.out_eq q] at hmem
  have hcoordChange_self : ∀ a, ∀ q ∈ baseSet a, ∀ v, coordChange a a q v = v := by
    intro a q hq v
    induction q using Quotient.inductionOn with
    | _ p =>
      rcases hq with ⟨ha, hya⟩
      have haa : p.1.val a.1 ≠ 0 ∧ p.1.val a.1 ≠ 0 := ⟨ha, ha⟩
      change (coordChangeRaw a a p) v = v
      dsimp only [coordChangeRaw]
      rw [ite_eq_left_of_eq_true _ _ (eq_true haa)]
      simp only [ContinuousLinearMap.comp_apply]
      have hmul : uAt a.1 p.1 * (uAt a.1 p.1)⁻¹ = 1 := mul_inv_cancel _
      rw [hmul]
      let ya := (uAt a.1 p.1)⁻¹ • p.2
      let w := (trivializationAt ℂ L a.2).symmL ℂ ya v
      change (trivializationAt ℂ L a.2).continuousLinearMapAt ℂ ((1 : ℂˣ) • ya) (ρ 1 ya w) = v
      have h1 : ((1 : ℂˣ) • ya) ∈ (trivializationAt ℂ L a.2).baseSet := by
        simpa [one_smul] using hya
      rw [(trivializationAt ℂ L a.2).continuousLinearMapAt_apply ℂ ((1 : ℂˣ) • ya),
        (trivializationAt ℂ L a.2).coe_linearMapAt ((1 : ℂˣ) • ya)]
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      change ((trivializationAt ℂ L a.2) ⟨(1 : ℂˣ) • ya, ρ 1 ya w⟩).2 = v
      rw [hρ_one ya w]
      have hback : ((trivializationAt ℂ L a.2) ⟨ya, w⟩).2 =
          (trivializationAt ℂ L a.2).continuousLinearMapAt ℂ ya w := by
        rw [(trivializationAt ℂ L a.2).continuousLinearMapAt_apply ℂ ya,
          (trivializationAt ℂ L a.2).coe_linearMapAt ya]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hya)]
      rw [hback]
      exact (trivializationAt ℂ L a.2).continuousLinearMapAt_symmL hya v
  have hcoordChange_comp : ∀ a b c, ∀ q ∈ baseSet a ∩ baseSet b ∩ baseSet c, ∀ v,
      (coordChange b c q) (coordChange a b q v) = coordChange a c q v := by
    intro a b c q hq v
    induction q using Quotient.inductionOn with
    | _ p =>
      rcases hq with ⟨⟨⟨ha, hya⟩, ⟨hb, hyb⟩⟩, ⟨hc, hyc⟩⟩
      have hab : p.1.val a.1 ≠ 0 ∧ p.1.val b.1 ≠ 0 := ⟨ha, hb⟩
      have hbc : p.1.val b.1 ≠ 0 ∧ p.1.val c.1 ≠ 0 := ⟨hb, hc⟩
      have hac : p.1.val a.1 ≠ 0 ∧ p.1.val c.1 ≠ 0 := ⟨ha, hc⟩
      change (coordChangeRaw b c p) ((coordChangeRaw a b p) v) = (coordChangeRaw a c p) v
      dsimp only [coordChangeRaw]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hab), ite_eq_left_of_eq_true _ _ (eq_true hbc),
        ite_eq_left_of_eq_true _ _ (eq_true hac)]
      simp only [ContinuousLinearMap.comp_apply]
      let ua := uAt a.1 p.1
      let ub := uAt b.1 p.1
      let uc := uAt c.1 p.1
      let ya := ua⁻¹ • p.2
      let yb := ub⁻¹ • p.2
      let yc := uc⁻¹ • p.2
      have hab_y : (ua * ub⁻¹) • ya = yb := by
        change (ua * ub⁻¹) • ua⁻¹ • p.2 = ub⁻¹ • p.2
        rw [← mul_smul]
        congr 1
        rw [mul_comm ua ub⁻¹, mul_assoc, mul_inv_cancel, mul_one]
      have hbc_y : (ub * uc⁻¹) • yb = yc := by
        change (ub * uc⁻¹) • ub⁻¹ • p.2 = uc⁻¹ • p.2
        rw [← mul_smul]
        congr 1
        rw [mul_comm ub uc⁻¹, mul_assoc, mul_inv_cancel, mul_one]
      have hac_y : (ua * uc⁻¹) • ya = yc := by
        change (ua * uc⁻¹) • ua⁻¹ • p.2 = uc⁻¹ • p.2
        rw [← mul_smul]
        congr 1
        rw [mul_comm ua uc⁻¹, mul_assoc, mul_inv_cancel, mul_one]
      have hratio : (ub * uc⁻¹) * (ua * ub⁻¹) = ua * uc⁻¹ := by
        rw [mul_comm (ub * uc⁻¹) (ua * ub⁻¹), mul_assoc, ← mul_assoc ub⁻¹ ub,
          inv_mul_cancel, one_mul]
      let w0 := (trivializationAt ℂ L a.2).symmL ℂ ya v
      let w1 := ρ (ua * ub⁻¹) ya w0
      change (trivializationAt ℂ L c.2).continuousLinearMapAt ℂ ((ub * uc⁻¹) • yb)
          (ρ (ub * uc⁻¹) yb ((trivializationAt ℂ L b.2).symmL ℂ yb
            ((trivializationAt ℂ L b.2).continuousLinearMapAt ℂ ((ua * ub⁻¹) • ya) w1))) =
        (trivializationAt ℂ L c.2).continuousLinearMapAt ℂ ((ua * uc⁻¹) • ya)
          (ρ (ua * uc⁻¹) ya w0)
      have hsymm : (⟨yb, (trivializationAt ℂ L b.2).symmL ℂ yb
          ((trivializationAt ℂ L b.2).continuousLinearMapAt ℂ ((ua * ub⁻¹) • ya) w1)⟩ :
          TotalSpace ℂ L) = ⟨(ua * ub⁻¹) • ya, w1⟩ := by
        have hstep : ∀ (y' : Y) (hy' : y' = yb) (w : L y'),
            (⟨yb, (trivializationAt ℂ L b.2).symmL ℂ yb
              ((trivializationAt ℂ L b.2).continuousLinearMapAt ℂ y' w)⟩ : TotalSpace ℂ L) =
            ⟨y', w⟩ := by
          rintro _ rfl w
          rw [(trivializationAt ℂ L b.2).symmL_continuousLinearMapAt hyb w]
        exact hstep ((ua * ub⁻¹) • ya) hab_y w1
      have hrho_eq : (⟨(ub * uc⁻¹) • yb,
          ρ (ub * uc⁻¹) yb ((trivializationAt ℂ L b.2).symmL ℂ yb
            ((trivializationAt ℂ L b.2).continuousLinearMapAt ℂ ((ua * ub⁻¹) • ya) w1))⟩ :
          TotalSpace ℂ L) =
          ⟨(ua * uc⁻¹) • ya, ρ (ua * uc⁻¹) ya w0⟩ := by
        have hlift := congrArg (fun x : TotalSpace ℂ L =>
          (⟨(ub * uc⁻¹) • x.1, ρ (ub * uc⁻¹) x.1 x.2⟩ : TotalSpace ℂ L)) hsymm
        dsimp only at hlift
        rw [hlift, ← hρ_mul (ub * uc⁻¹) (ua * ub⁻¹) ya w0, hratio]
      have hbc_mem : (ub * uc⁻¹) • yb ∈ (trivializationAt ℂ L c.2).baseSet := by
        rwa [hbc_y]
      have hac_mem : (ua * uc⁻¹) • ya ∈ (trivializationAt ℂ L c.2).baseSet := by
        rwa [hac_y]
      rw [(trivializationAt ℂ L c.2).continuousLinearMapAt_apply ℂ ((ub * uc⁻¹) • yb),
        (trivializationAt ℂ L c.2).coe_linearMapAt ((ub * uc⁻¹) • yb),
        (trivializationAt ℂ L c.2).continuousLinearMapAt_apply ℂ ((ua * uc⁻¹) • ya),
        (trivializationAt ℂ L c.2).coe_linearMapAt ((ua * uc⁻¹) • ya)]
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbc_mem),
        ite_eq_left_of_eq_true _ _ (eq_true hac_mem)]
      exact congrArg (fun x : TotalSpace ℂ L => ((trivializationAt ℂ L c.2) x).2) hrho_eq
  have hcontinuousOn_coordChange :
      ∀ a b, ContinuousOn (coordChange a b) (baseSet a ∩ baseSet b) := by
    intro a b
    apply (isQuotientMap_quotient_mk'.continuousOn_isOpen_iff
      ((hisOpen_baseSet a).inter (hisOpen_baseSet b))).mpr
    let U : Set (↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y) :=
      Quotient.mk' ⁻¹' (baseSet a ∩ baseSet b)
    have hEq : Set.EqOn (coordChange a b ∘ Quotient.mk')
        ((fun p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y => coordChangeRaw a b p 1) •
          fun _ => ContinuousLinearMap.id ℂ ℂ) U := by
      intro p _
      apply ContinuousLinearMap.ext
      intro z
      change coordChangeRaw a b p z = coordChangeRaw a b p 1 * z
      have hz : z = z • (1 : ℂ) := by simp
      conv_lhs => rw [hz, map_smul]
      simp [mul_comm]
    refine (ContinuousOn.smul (f := fun p => coordChangeRaw a b p 1)
      (g := fun _ => ContinuousLinearMap.id ℂ ℂ) ?_ continuousOn_const).congr hEq
    let ea := trivializationAt ℂ L a.2
    let eb := trivializationAt ℂ L b.2
    let f1 : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y → ℂˣ × TotalSpace ℂ L := fun p =>
      (uAt a.1 p.1 * (uAt b.1 p.1)⁻¹,
        TotalSpace.mk' ℂ ((uAt a.1 p.1)⁻¹ • p.2) (ea.symm ((uAt a.1 p.1)⁻¹ • p.2) 1))
    let f2 : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y → ℂ := fun p =>
      (eb ⟨(f1 p).1 • (f1 p).2.1, ρ (f1 p).1 (f1 p).2.1 (f1 p).2.2⟩).2
    have hf2_eq : Set.EqOn (fun p => coordChangeRaw a b p 1) f2 U := by
      intro p hp
      rcases hp with ⟨⟨ha, hya⟩, ⟨hb, hyb⟩⟩
      have hab : p.1.val a.1 ≠ 0 ∧ p.1.val b.1 ≠ 0 := ⟨ha, hb⟩
      dsimp only [coordChangeRaw]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hab)]
      simp only [ContinuousLinearMap.comp_apply]
      have hab_y : (uAt a.1 p.1 * (uAt b.1 p.1)⁻¹) • (uAt a.1 p.1)⁻¹ • p.2 =
          (uAt b.1 p.1)⁻¹ • p.2 := by
        rw [← mul_smul]
        congr 1
        rw [mul_comm (uAt a.1 p.1) (uAt b.1 p.1)⁻¹, mul_assoc, mul_inv_cancel, mul_one]
      have hmem_b : (uAt a.1 p.1 * (uAt b.1 p.1)⁻¹) • (uAt a.1 p.1)⁻¹ • p.2 ∈ eb.baseSet := by
        rwa [hab_y]
      rw [eb.continuousLinearMapAt_apply ℂ ((uAt a.1 p.1 * (uAt b.1 p.1)⁻¹) • (uAt a.1 p.1)⁻¹ • p.2),
        eb.coe_linearMapAt ((uAt a.1 p.1 * (uAt b.1 p.1)⁻¹) • (uAt a.1 p.1)⁻¹ • p.2)]
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hmem_b), ea.symmL_apply hya 1]
    refine ContinuousOn.congr ?_ hf2_eq
    have hUa : U ⊆ {p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y | p.1.val a.1 ≠ 0} :=
      fun _ hp => hp.1.1
    have hUb : U ⊆ {p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y | p.1.val b.1 ≠ 0} :=
      fun _ hp => hp.2.1
    have hcont_ua : ContinuousOn (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y =>
        uAt a.1 p.1) U := (huAt_contOn a.1).mono hUa
    have hcont_ub : ContinuousOn (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y =>
        uAt b.1 p.1) U := (huAt_contOn b.1).mono hUb
    have hcont_ratio : ContinuousOn
        (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y =>
          uAt a.1 p.1 * (uAt b.1 p.1)⁻¹) U :=
      hcont_ua.mul hcont_ub.inv
    have hcont_ya : ContinuousOn
        (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y => (uAt a.1 p.1)⁻¹ • p.2) U :=
      hcont_ua.inv.smul continuousOn_snd
    have hcont_symm : ContinuousOn
        (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y =>
          TotalSpace.mk' ℂ ((uAt a.1 p.1)⁻¹ • p.2) (ea.symm ((uAt a.1 p.1)⁻¹ • p.2) 1)) U :=
      ea.continuousOn_symm.comp (hcont_ya.prodMk continuousOn_const) fun p hp =>
        ⟨hp.1.2, trivial⟩
    have hcont_f1 : ContinuousOn f1 U := hcont_ratio.prodMk hcont_symm
    have hcont_act : ContinuousOn
        (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y =>
          (⟨(f1 p).1 • (f1 p).2.1, ρ (f1 p).1 (f1 p).2.1 (f1 p).2.2⟩ : TotalSpace ℂ L)) U :=
      hρ_cont.comp_continuousOn hcont_f1
    have hmaps_b : Set.MapsTo
        (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) × Y =>
          (⟨(f1 p).1 • (f1 p).2.1, ρ (f1 p).1 (f1 p).2.1 (f1 p).2.2⟩ : TotalSpace ℂ L))
        U eb.source := by
      intro p hp
      rw [eb.mem_source]
      change (uAt a.1 p.1 * (uAt b.1 p.1)⁻¹) • (uAt a.1 p.1)⁻¹ • p.2 ∈ eb.baseSet
      have hab_y : (uAt a.1 p.1 * (uAt b.1 p.1)⁻¹) • (uAt a.1 p.1)⁻¹ • p.2 =
          (uAt b.1 p.1)⁻¹ • p.2 := by
        rw [← mul_smul]
        congr 1
        rw [mul_comm (uAt a.1 p.1) (uAt b.1 p.1)⁻¹, mul_assoc, mul_inv_cancel, mul_one]
      rw [hab_y]
      exact hp.2.2
    exact continuous_snd.comp_continuousOn (eb.continuousOn_toFun.comp hcont_act hmaps_b)
  { baseSet := baseSet
    isOpen_baseSet := hisOpen_baseSet
    indexAt := indexAt
    mem_baseSet_at := hmem_baseSet_at
    coordChange := coordChange
    coordChange_self := hcoordChange_self
    continuousOn_coordChange := hcontinuousOn_coordChange
    coordChange_comp := hcoordChange_comp }

end HodgeAtoms
