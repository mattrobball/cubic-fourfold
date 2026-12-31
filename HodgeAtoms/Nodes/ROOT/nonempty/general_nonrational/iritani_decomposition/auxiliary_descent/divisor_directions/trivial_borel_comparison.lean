module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
public import Mathlib.Topology.VectorBundle.Basic

public section

open Bundle CategoryTheory
open scoped Bundle

namespace HodgeAtoms

/-- For a trivial `ℂˣ`-action on `Y` and a fibrewise trivial lift `ρ` on a line bundle `L`,
the Borel associated line bundle `E_k ×_T L` is the pullback of `L` along the finite-model
projection `E_k ×_T Y → Y`: chart membership and coordinate changes are those of `L` at the
projected point (with the usual nonzero-coordinate condition on the stage representative). -/
theorem borelAssociatedLineBundle_trivialAction_comparison
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y)
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hρtriv : ∀ (t : ℂˣ) (y : Y) (v : L y), HEq (ρ t y v) v)
    (hρ_one : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (k : ℕ) :
    (∀ (a : Fin (k + 1) × Y) (q : borelApproximation Y k),
      q ∈ (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont k).baseSet a ↔
        (Quotient.out q).1.val a.1 ≠ 0 ∧
          finiteModelProjection Y htriv k q ∈ (trivializationAt ℂ L a.2).baseSet) ∧
    (∀ (a b : Fin (k + 1) × Y) (q : borelApproximation Y k),
      (Quotient.out q).1.val a.1 ≠ 0 → (Quotient.out q).1.val b.1 ≠ 0 →
      (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont k).coordChange a b q =
        (trivializationAt ℂ L b.2).continuousLinearMapAt ℂ (finiteModelProjection Y htriv k q)
          ∘L (trivializationAt ℂ L a.2).symmL ℂ (finiteModelProjection Y htriv k q)) := by
  let uOf : Fin (k + 1) → (Fin (k + 1) → ℂ) → ℂˣ := fun i e =>
    if h : e i ≠ 0 then Units.mk0 (e i) h else 1
  have formula_base : ∀ (a : Fin (k + 1) × Y) (q : borelApproximation Y k),
      q ∈ (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont k).baseSet a ↔
        (Quotient.out q).1.val a.1 ≠ 0 ∧
          (uOf a.1 (Quotient.out q).1.val)⁻¹ • (Quotient.out q).2 ∈
            (trivializationAt ℂ L a.2).baseSet := by
    intro a q
    dsimp [borelAssociatedLineBundle, uOf]
    conv_lhs => rw [← Quotient.out_eq q]
    exact Iff.rfl
  have formula_coord : ∀ (a b : Fin (k + 1) × Y) (q : borelApproximation Y k)
      (ha : (Quotient.out q).1.val a.1 ≠ 0) (hb : (Quotient.out q).1.val b.1 ≠ 0),
      (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont k).coordChange a b q =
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
    dsimp [borelAssociatedLineBundle, uOf]
    conv_lhs => rw [← Quotient.out_eq q]
    simp [ha, hb]
  have hπ : ∀ q : borelApproximation Y k,
      finiteModelProjection Y htriv k q = (Quotient.out q).2 := by
    intro q
    conv_lhs => rw [← Quotient.out_eq q]
    change TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
        (Quotient.mk (MulAction.orbitRel ℂˣ _) (Quotient.out q)) = (Quotient.out q).2
    rw [TauCeti.MulAction.orbitRelQuotientLift_mk]
  have hcong_symm : ∀ {z₁ z₂ : Y} (hzz : z₁ = z₂)
      (t : Bundle.Trivialization ℂ (π ℂ L)) [Bundle.Trivialization.IsLinear ℂ t] (w : ℂ),
      HEq (t.symmL ℂ z₁ w) (t.symmL ℂ z₂ w) := by
    intro z₁ z₂ hzz t _ w
    subst hzz
    exact HEq.rfl
  have hcong_rho : ∀ {z₁ z₂ : Y} (hzz : z₁ = z₂) (r : ℂˣ) (u : L z₁) (u' : L z₂),
      HEq u u' → HEq (ρ r z₁ u) (ρ r z₂ u') := by
    intro z₁ z₂ hzz r u u' huu
    subst hzz
    rw [eq_of_heq huu]
  have hcong_clm : ∀ {z₁ z₂ : Y} (hzz : z₁ = z₂)
      (t : Bundle.Trivialization ℂ (π ℂ L)) [Bundle.Trivialization.IsLinear ℂ t]
      (u : L z₁) (u' : L z₂),
      HEq u u' → t.continuousLinearMapAt ℂ z₁ u = t.continuousLinearMapAt ℂ z₂ u' := by
    intro z₁ z₂ hzz t _ u u' huu
    subst hzz
    rw [eq_of_heq huu]
  constructor
  · intro a q
    rw [formula_base a q, hπ q]
    exact ⟨fun h => ⟨h.1, by rw [htriv] at h; exact h.2⟩,
      fun h => ⟨h.1, by rw [htriv]; exact h.2⟩⟩
  · intro a b q ha hb
    rw [hπ q]
    apply ContinuousLinearMap.ext
    intro v
    rw [formula_coord a b q ha hb]
    simp only [ContinuousLinearMap.comp_apply]
    set r := uOf a.1 (Quotient.out q).1.val * (uOf b.1 (Quotient.out q).1.val)⁻¹ with hr
    set s := (uOf a.1 (Quotient.out q).1.val)⁻¹ with hs
    set y := (Quotient.out q).2 with hydef
    have hya : s • y = y := htriv s y
    have hw : HEq ((trivializationAt ℂ L a.2).symmL ℂ (s • y) v)
        ((trivializationAt ℂ L a.2).symmL ℂ y v) :=
      hcong_symm hya _ _
    have hρstep : HEq (ρ r (s • y) ((trivializationAt ℂ L a.2).symmL ℂ (s • y) v))
        (ρ r y ((trivializationAt ℂ L a.2).symmL ℂ y v)) :=
      hcong_rho hya r _ _ hw
    have hρstep2 : HEq (ρ r (s • y) ((trivializationAt ℂ L a.2).symmL ℂ (s • y) v))
        ((trivializationAt ℂ L a.2).symmL ℂ y v) :=
      hρstep.trans (hρtriv r y _)
    exact hcong_clm ((htriv r (s • y)).trans hya) _ _ _ hρstep2

end HodgeAtoms
