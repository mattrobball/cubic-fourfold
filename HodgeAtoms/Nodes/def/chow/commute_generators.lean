module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- An endomorphism commuting with the image of every degree-one generator
`1 ⊗ m` of a symmetric algebra on a rationalized lattice commutes with the image
of every element of the algebra. -/
theorem commute_symAlg_apply_iff {M V : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup V] [Module ℚ V]
    (φ : SymmetricAlgebra ℚ (ℚ ⊗[ℤ] M) →ₐ[ℚ] Module.End ℚ V) (T : Module.End ℚ V) :
    (∀ a, Commute T (φ a)) ↔
      ∀ m : M, Commute T (φ (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] m))) := by
  refine ⟨fun h m => h _, fun h a => ?_⟩
  have key : ∀ t : ℚ ⊗[ℤ] M, Commute T (φ (SymmetricAlgebra.ι ℚ _ t)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul q m =>
        have hsmul : q • ((1 : ℚ) ⊗ₜ[ℤ] m) = q ⊗ₜ[ℤ] m := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have hι : SymmetricAlgebra.ι ℚ _ (q ⊗ₜ[ℤ] m) =
            algebraMap ℚ _ q * SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] m) := by
          rw [← hsmul, map_smul, Algebra.smul_def]
        rw [hι, map_mul, AlgHom.commutes]
        exact Commute.mul_right (Algebra.commutes q T).symm (h m)
    | add x y hx hy =>
        simp only [map_add]
        exact Commute.add_right hx hy
  induction a using SymmetricAlgebra.induction with
  | algebraMap q =>
      rw [AlgHom.commutes]
      exact (Algebra.commutes q T).symm
  | ι t => exact key t
  | mul a b ha hb =>
      rw [map_mul]
      exact Commute.mul_right ha hb
  | add a b ha hb =>
      rw [map_add]
      exact Commute.add_right ha hb

end HodgeAtoms
