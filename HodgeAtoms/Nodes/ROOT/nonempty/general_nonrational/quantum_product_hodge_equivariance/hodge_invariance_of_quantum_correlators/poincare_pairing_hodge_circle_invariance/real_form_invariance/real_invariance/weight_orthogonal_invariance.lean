module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Circle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api

@[expose] public section

namespace HodgeAtoms

open TauCeti TauCeti.Hodge

/-- Weight orthogonality implies circle invariance for the complex weight action. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.real_invariance.weight_orthogonal_invariance"]
theorem weight_orthogonal_invariance
    {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W}
    (D : CircleAction.Bigrading W ω)
    (B : LinearMap.BilinForm ℂ W)
    (horth : ∀ (a b : ℤ), a + b ≠ 0 → ∀ (x y : W),
      x ∈ ⨆ p : ℤ, D.piece (p, p - a) → y ∈ ⨆ p : ℤ, D.piece (p, p - b) → B x y = 0)
    (z : Circle) (x y : W) :
    B (D.complexWeightAction z x) (D.complexWeightAction z y) = B x y := by
  have hpiece : ∀ (pq rs : ℤ × ℤ) (x y : W),
      x ∈ D.piece pq → y ∈ D.piece rs →
      B (D.complexWeightAction z x) (D.complexWeightAction z y) = B x y := by
    intro pq rs x y hx hy
    obtain ⟨p, q⟩ := pq
    obtain ⟨r, s⟩ := rs
    have hxW : x ∈ ⨆ p' : ℤ, D.piece (p', p' - (p - q)) := by
      have h : p - (p - q) = q := by omega
      have hx' : x ∈ D.piece (p, p - (p - q)) := by
        rw [h]
        exact hx
      exact Submodule.mem_iSup_of_mem p hx'
    have hyW : y ∈ ⨆ p' : ℤ, D.piece (p', p' - (r - s)) := by
      have h : r - (r - s) = s := by omega
      have hy' : y ∈ D.piece (r, r - (r - s)) := by
        rw [h]
        exact hy
      exact Submodule.mem_iSup_of_mem r hy'
    have hax : D.complexWeightAction z x = ((z : ℂ) ^ (p - q)) • x :=
      D.complexWeightAction_apply_of_mem z hx
    have hay : D.complexWeightAction z y = ((z : ℂ) ^ (r - s)) • y :=
      D.complexWeightAction_apply_of_mem z hy
    have hBsmul : B (((z : ℂ) ^ (p - q)) • x) (((z : ℂ) ^ (r - s)) • y)
        = ((z : ℂ) ^ (p - q) * (z : ℂ) ^ (r - s)) * B x y := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hax, hay, hBsmul]
    by_cases hsum : (p - q) + (r - s) = 0
    · have hmul : (z : ℂ) ^ (p - q) * (z : ℂ) ^ (r - s) = 1 := by
        have hne : (z : ℂ) ≠ 0 := z.coe_ne_zero
        calc (z : ℂ) ^ (p - q) * (z : ℂ) ^ (r - s)
            = (z : ℂ) ^ ((p - q) + (r - s)) := by rw [zpow_add₀ hne]
          _ = 1 := by rw [hsum, zpow_zero]
      rw [hmul, one_mul]
    · have h0 : B x y = 0 := horth (p - q) (r - s) hsum x y hxW hyW
      rw [h0, mul_zero]
  have hmem : ∀ v : W, v ∈ ⨆ pq, D.piece pq := by
    intro v
    rw [D.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  have hmain : ∀ (x y : W),
      B (D.complexWeightAction z x) (D.complexWeightAction z y) = B x y := by
    intro x y
    refine Submodule.iSup_induction D.piece
      (motive := fun x => B (D.complexWeightAction z x) (D.complexWeightAction z y) = B x y)
      (hmem x) ?_ ?_ ?_
    · intro pq x0 hx0
      refine Submodule.iSup_induction D.piece
        (motive := fun y' => B (D.complexWeightAction z x0) (D.complexWeightAction z y') = B x0 y')
        (hmem y) ?_ ?_ ?_
      · intro rs y1 hy1
        exact hpiece pq rs x0 y1 hx0 hy1
      · simp
      · intro y1 y2 ih1 ih2
        simp only [map_add, ih1, ih2]
    · simp
    · intro x1 x2 ih1 ih2
      simp only [map_add, LinearMap.add_apply, ih1, ih2]
  exact hmain x y

end HodgeAtoms
