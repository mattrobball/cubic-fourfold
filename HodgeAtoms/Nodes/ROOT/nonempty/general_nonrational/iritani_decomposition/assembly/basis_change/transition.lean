module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.product_extensions.graded_product_descent.quantum_poincare_basis_homogeneous

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The matrix that writes one homogeneous rational basis in terms of another is invertible, and
it and its inverse only link classes of equal degree. -/
theorem exists_inverse_transition (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ ψ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hψ : ∀ i, ∃ a, ψ i = DirectSum.of _ (e i) a)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ α, (quantumPoincareBasis Y ψ).1 α =
      ∑ β, M β α • (quantumPoincareBasis Y φ).1 β) :
    ∃ P : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ, M * P = 1 ∧ P * M = 1 ∧
      (∀ β α, P β α ≠ 0 → e β = e α) ∧ ∀ β α, M β α ≠ 0 → e β = e α := by
  -- The entries of `M` are the coordinates of the `ψ` quantum Poincaré basis vector in the
  -- `φ` quantum Poincaré basis, so `M` is that change-of-basis matrix. Reading the coordinates
  -- off `hM` with `Module.Basis.repr` shows this entrywise.
  have hMeq : M = (quantumPoincareBasis Y φ).1.toMatrix (quantumPoincareBasis Y ψ).1 := by
    ext β α
    rw [Module.Basis.toMatrix_apply]
    have h := hM α
    conv_rhs => rw [h]
    rw [map_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ γ, (quantumPoincareBasis Y φ).1.repr
        (M γ α • (quantumPoincareBasis Y φ).1 γ) = M γ α • Finsupp.single γ 1 := fun γ => by
      rw [map_smul, Module.Basis.repr_self]
    simp only [hterm, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- Take `P` to be the change-of-basis matrix in the other direction. The two products are
  -- `Module.Basis.toMatrix_mul_toMatrix_flip` applied in both orders.
  refine ⟨(quantumPoincareBasis Y ψ).1.toMatrix (quantumPoincareBasis Y φ).1, ?_, ?_, ?_, ?_⟩
  · rw [hMeq, Module.Basis.toMatrix_mul_toMatrix_flip]
  · rw [hMeq, Module.Basis.toMatrix_mul_toMatrix_flip]
  · -- Degrees: the `φ` quantum Poincaré basis vector `α` is supported in degree `e α`, so its
    -- coordinates in the `ψ` quantum Poincaré basis vanish at indices of a different degree.
    intro β α hP
    by_contra hne
    obtain ⟨a, ha⟩ := quantumPoincareBasis_fst_homogeneous Y φ e hφ α
    have hz := quantumPoincareBasis_repr_eq_zero_of_ne Y ψ e hψ (e α) a β hne
    have hP0 : ((quantumPoincareBasis Y ψ).1.toMatrix (quantumPoincareBasis Y φ).1) β α = 0 := by
      rw [Module.Basis.toMatrix_apply, ha]
      exact hz
    exact hP hP0
  · -- Degrees: the `ψ` quantum Poincaré basis vector `α` is supported in degree `e α`, so its
    -- coordinates in the `φ` quantum Poincaré basis vanish at indices of a different degree.
    intro β α hM0
    by_contra hne
    obtain ⟨a, ha⟩ := quantumPoincareBasis_fst_homogeneous Y ψ e hψ α
    have hz := quantumPoincareBasis_repr_eq_zero_of_ne Y φ e hφ (e α) a β hne
    have hM0' : M β α = 0 := by
      rw [hMeq, Module.Basis.toMatrix_apply, ha]
      exact hz
    exact hM0 hM0'

end HodgeAtoms
