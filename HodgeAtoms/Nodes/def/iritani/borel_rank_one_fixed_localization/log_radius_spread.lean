module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Homotopy.Equiv
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.equivariant_stage_equivalence

public section

open CategoryTheory Set

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- The positive real unit `exp r`, continuous in `r`. -/
private theorem exists_expUnit : ∃ E : C(ℝ, ℂˣ), E 0 = 1 ∧ (∀ r s, E (r + s) = E r * E s) ∧
    ∀ r, ‖(E r : ℂ)‖ = Real.exp r := by
  refine ⟨⟨fun r => Units.mk0 (Complex.exp r) (Complex.exp_ne_zero _), ?_⟩, ?_, ?_, ?_⟩
  · refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact Complex.continuous_exp.comp Complex.continuous_ofReal
    · have h : (fun r : ℝ => (Complex.exp (r : ℂ))⁻¹) = fun r : ℝ => Complex.exp (-(r : ℂ)) := by
        funext r
        rw [Complex.exp_neg]
      change Continuous fun r : ℝ => (Complex.exp (r : ℂ))⁻¹
      rw [h]
      exact Complex.continuous_exp.comp Complex.continuous_ofReal.neg
  · exact Units.ext (by simp)
  · intro r s
    exact Units.ext (by simp [Complex.exp_add])
  · intro r
    simp [Complex.norm_exp]

/-- A neighborhood of the fixed set that deformation retracts onto it equivariantly for the unit
circle spreads, along the log radius, to an invariant neighborhood in the product with the real
line, for which the inclusion of the fixed part is an equivalence on every Borel stage. -/
theorem borelLogRadiusStages_of_circleRetraction
    {N F : Type} [TopologicalSpace N] [MulAction ℂˣ N] [ContinuousSMul ℂˣ N]
    [MulAction ℂˣ ℝ] [ContinuousSMul ℂˣ ℝ]
    (hact : ∀ (t : ℂˣ) (r : ℝ), t • r = Real.log ‖(t : ℂ)‖ + r)
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (i : C(F, N)) (hi : ∀ (t : ℂˣ) (x : F), i (t • x) = t • i x)
    (hemb : Topology.IsEmbedding i) (hfixed : range i = MulAction.fixedPoints ℂˣ N)
    (V : Set N) (hV : IsOpen V) (hiV : ∀ x, i x ∈ V)
    (h : unitInterval × N → N) (hh : ContinuousOn h (univ ×ˢ V))
    (hVs : ∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ∀ y ∈ V, t • y ∈ V)
    (hmem : ∀ s, ∀ y ∈ V, h (s, y) ∈ V) (h0 : ∀ y ∈ V, h (0, y) = y)
    (h1 : ∀ y ∈ V, h (1, y) ∈ range i) (hfix : ∀ s x, h (s, i x) = i x)
    (hsm : ∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ∀ s, ∀ y ∈ V, h (s, t • y) = t • h (s, y)) :
    ∃ U : SubMulAction ℂˣ (ℝ × N), IsOpen (U : Set (ℝ × N)) ∧
      ∃ hiU : ∀ x : ℝ × F, (x.1, i x.2) ∈ U,
        ∀ k, ∃ e : ContinuousMap.HomotopyEquiv (borelApproximation (ℝ × F) k)
            (borelApproximation U k),
          TopCat.ofHom e.toFun =
            borelApproximationMap
              (⟨fun x => ⟨(x.1, i x.2), hiU x⟩,
                (continuous_fst.prodMk (i.continuous.comp continuous_snd)).subtype_mk _⟩ :
                C(ℝ × F, U)) (fun t x => Subtype.ext (Prod.ext rfl (hi t x.2))) k := by
  obtain ⟨E, E0, Eadd, Enorm⟩ := exists_expUnit
  have Eneg (r : ℝ) (y : N) : E r • E (-r) • y = y := by
    rw [smul_smul, ← Eadd, add_neg_cancel, E0, one_smul]
  have hiF (x : F) (t : ℂˣ) : t • i x = i x := by
    have : i x ∈ MulAction.fixedPoints ℂˣ N := hfixed ▸ mem_range_self x
    exact this t
  have hsF (x : F) (t : ℂˣ) : t • x = x := hemb.injective ((hi t x).trans (hiF x t))
  -- The unit part of `t` moves the normalized point.
  have hunit (t : ℂˣ) : ‖((t * E (-Real.log ‖(t : ℂ)‖) : ℂˣ) : ℂ)‖ = 1 := by
    have ht : 0 < ‖(t : ℂ)‖ := norm_pos_iff.2 t.ne_zero
    rw [Units.val_mul, norm_mul, Enorm, Real.exp_neg, Real.exp_log ht, mul_inv_cancel₀ ht.ne']
  have hmove (t : ℂˣ) (r : ℝ) (y : N) : E (-(t • r)) • t • y =
      (t * E (-Real.log ‖(t : ℂ)‖)) • E (-r) • y := by
    rw [hact, neg_add, Eadd, smul_smul, smul_smul]
    congr 1
    rw [mul_comm, ← mul_assoc]
  let U : SubMulAction ℂˣ (ℝ × N) :=
    { carrier := {p | E (-p.1) • p.2 ∈ V}
      smul_mem' := fun t p hp => by
        change E (-(t • p.1)) • t • p.2 ∈ V
        rw [hmove]
        exact hVs _ (hunit t) _ hp }
  have hUmem (p : U) : E (-p.val.1) • p.val.2 ∈ V := p.2
  have hnorm : Continuous fun p : ℝ × N => E (-p.1) • p.2 :=
    (E.continuous.comp continuous_fst.neg).smul continuous_snd
  have hUo : IsOpen (U : Set (ℝ × N)) := hV.preimage hnorm
  have hiU (x : ℝ × F) : (x.1, i x.2) ∈ U := by
    change E (-x.1) • i x.2 ∈ V
    rw [hiF]
    exact hiV _
  refine ⟨U, hUo, hiU, fun k => ?_⟩
  have hcU : Continuous fun p : unitInterval × U => h (p.1, E (-p.2.val.1) • p.2.val.2) :=
    hh.comp_continuous (continuous_fst.prodMk (hnorm.comp (continuous_subtypeVal.comp
      continuous_snd))) fun p => ⟨mem_univ _, hUmem p.2⟩
  have hsU (s : unitInterval) (t : ℂˣ) (p : U) :
      h (s, E (-(t • p.val.1)) • t • p.val.2) =
        (t * E (-Real.log ‖(t : ℂ)‖)) • h (s, E (-p.val.1) • p.val.2) := by
    rw [hmove, hsm _ (hunit t) s _ (hUmem p)]
  -- The retraction.
  let e₀ := hemb.toHomeomorph
  have hc1 : Continuous fun p : U => h (1, E (-p.val.1) • p.val.2) :=
    hcU.comp (continuous_const.prodMk continuous_id)
  let g : C(U, ℝ × F) :=
    { toFun := fun p => (p.val.1, e₀.symm ⟨h (1, E (-p.val.1) • p.val.2), h1 _ (hUmem p)⟩)
      continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk
        (e₀.symm.continuous.comp (hc1.subtype_mk _)) }
  have hig (p : U) : i (g p).2 = h (1, E (-p.val.1) • p.val.2) :=
    congrArg Subtype.val (e₀.apply_symm_apply ⟨h (1, E (-p.val.1) • p.val.2), h1 _ (hUmem p)⟩)
  let G : C(unitInterval × U, U) :=
    { toFun := fun p => ⟨(p.2.val.1, E p.2.val.1 • h (p.1, E (-p.2.val.1) • p.2.val.2)), by
        change E (-p.2.val.1) • E p.2.val.1 • _ ∈ V
        rw [smul_smul, ← Eadd, neg_add_cancel, E0, one_smul]
        exact hmem _ _ (hUmem p.2)⟩
      continuous_toFun := by
        have hr : Continuous fun p : unitInterval × U => p.2.val.1 :=
          continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)
        exact (hr.prodMk ((E.continuous.comp hr).smul hcU)).subtype_mk _ }
  refine borelApproximationMap_homotopyEquiv_of_retraction _ _ g ?_ ?_ G ?_ ?_ ?_ k
  · intro t p
    refine Prod.ext rfl (hemb.injective ?_)
    change i (g (t • p)).2 = i (t • (g p).2)
    rw [hi, hiF, hig, hig]
    have h2 := hsU 1 t p
    obtain ⟨x, hx⟩ := h1 _ (hUmem p)
    rw [← hx, hiF] at h2
    rw [← hx]
    exact h2
  · intro x
    refine Prod.ext rfl (hemb.injective ?_)
    rw [hig]
    change h (1, E (-x.1) • i x.2) = i x.2
    rw [hiF, hfix]
  · intro p
    refine Subtype.ext (Prod.ext rfl ?_)
    change E p.val.1 • h (0, E (-p.val.1) • p.val.2) = p.val.2
    rw [h0 _ (hUmem p), Eneg]
  · intro p
    refine Subtype.ext (Prod.ext rfl ?_)
    change E p.val.1 • h (1, E (-p.val.1) • p.val.2) = i (g p).2
    rw [hig]
    obtain ⟨x, hx⟩ := h1 _ (hUmem p)
    rw [← hx, hiF]
  · intro s t p
    refine Subtype.ext (Prod.ext rfl ?_)
    change E (t • p.val.1) • h (s, E (-(t • p.val.1)) • t • p.val.2) =
      t • E p.val.1 • h (s, E (-p.val.1) • p.val.2)
    rw [hsU, hact, Eadd, smul_smul, smul_smul]
    congr 1
    have h3 : E (Real.log ‖(t : ℂ)‖) * E (-Real.log ‖(t : ℂ)‖) = 1 := by
      rw [← Eadd, add_neg_cancel, E0]
    calc E (Real.log ‖(t : ℂ)‖) * E p.val.1 * (t * E (-Real.log ‖(t : ℂ)‖))
        = t * E p.val.1 * (E (Real.log ‖(t : ℂ)‖) * E (-Real.log ‖(t : ℂ)‖)) := by
          simp only [mul_comm, mul_left_comm]
      _ = t * E p.val.1 := by rw [h3, mul_one]

end HodgeAtoms
