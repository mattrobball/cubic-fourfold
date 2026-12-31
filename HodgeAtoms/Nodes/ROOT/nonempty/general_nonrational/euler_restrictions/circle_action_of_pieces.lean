module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api

@[expose] public section

open TauCeti TauCeti.Hodge

namespace HodgeAtoms

/-- Let `D` be a finite Hodge bigrading of `W`, let `e : W ≃ Y'` be a complex-linear equivalence
carrying each piece `(p, q)` with `p, q ≥ 0` onto `P p.toNat q.toNat` and every other piece to
zero. If an automorphism `a` of `W` acts through `e` on each `P p q` by `z ^ (p - q)`, then `a` is
the weight action of `z`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.circle_action_of_pieces"]
theorem eq_complexWeightAction_of_pieces
    {W Y' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup Y'] [Module ℂ Y']
    {ω : Conjugation W} (D : CircleAction.Bigrading W ω) (e : W ≃ₗ[ℂ] Y') (a : W ≃ₗ[ℂ] W)
    (z : Circle) (P : ℕ → ℕ → Submodule ℂ Y')
    (hpieces : ∀ p q : ℤ, (D.piece (p, q)).map e.toLinearMap =
      if 0 ≤ p ∧ 0 ≤ q then P p.toNat q.toNat else ⊥)
    (ha : ∀ (p q : ℕ) (x : Y'), x ∈ P p q → e (a (e.symm x)) = (z : ℂ) ^ ((p : ℤ) - q) • x)
    (v : W) : a v = D.complexWeightAction z v := by
  have hv : v ∈ ⨆ pq, D.piece pq := by
    rw [D.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem pq x hx =>
      rw [CircleAction.Bigrading.complexWeightAction_apply_of_mem D z hx]
      obtain ⟨p, q⟩ := pq
      have hmem : e x ∈ (D.piece (p, q)).map e.toLinearMap := ⟨x, hx, rfl⟩
      rw [hpieces p q] at hmem
      by_cases h : 0 ≤ p ∧ 0 ≤ q
      · rw [ite_eq_left h] at hmem
        have h1 := ha _ _ _ hmem
        rw [LinearEquiv.symm_apply_apply, Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2] at h1
        exact e.injective (by simpa using h1)
      · rw [ite_eq_right h, Submodule.mem_bot] at hmem
        have hx0 : x = 0 := e.injective (by simpa using hmem)
        simp [hx0]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]

end HodgeAtoms
