module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_chain_rule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_pairing_sign_commute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.sigma_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.transfer
public section
open CategoryTheory
namespace HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings
local notation "Pos" => {n : ℕ // 0 < n}

theorem finiteSlice_transfer_weights {A B : Type} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] (ε : A ≃ₐ[ℂ] B) {R : Type} [AddCommGroup R]
    (φ : R → B) (z : A) (S : Finset Pos) (D : Pos → R → R)
    (L : A → A) (T : B → B) (h : ∀ x, ε (L x) = T (ε x))
    (c : R → R)
    (chain : ∃ w : Pos → B, (∀ i ∈ S, ε z * w i = w i * ε z) ∧
      ∀ x, T (φ x) = φ (c x) + ∑ j ∈ S, w j * φ (D j x)) :
    ∃ w : Pos → A, (∀ i ∈ S, z * w i = w i * z) ∧
      ∀ x, L (ε.symm (φ x)) = ε.symm (φ (c x)) + ∑ j ∈ S, w j * ε.symm (φ (D j x)) := by
  obtain ⟨w, hw, hc⟩ := chain
  refine ⟨fun j => ε.symm (w j), ?_, ?_⟩
  · intro i hi
    apply ε.injective
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using hw i hi
  · intro x
    apply ε.injective
    rw [h, AlgEquiv.apply_symm_apply, hc]
    simp only [map_add, map_sum, map_mul, AlgEquiv.apply_symm_apply]

end HodgeAtoms
