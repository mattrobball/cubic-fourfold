module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.BigOperators

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Expanding the image of a column in a second pair of bases multiplies its
coefficient matrix on the right by the source transition and on the left by
the target transition. This only requires expansions of the chosen vectors. -/
theorem reconstructed_block_tensor_image
    {R T V W : Type*} [CommRing R] [Ring T] [Algebra R T]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {K I J L : Type*} [Fintype K] [Fintype I] [Fintype L]
    (F : V ⊗[R] T →ₗ[R] W ⊗[R] T) (v : K → V) (w : I → W)
    (c : J → V) (d : L → W) (B : Matrix L I R) (C : Matrix K J R)
    (hw : ∀ s, w s = ∑ i, B i s • d i)
    (hc : ∀ a, c a = ∑ b, C b a • v b)
    (P : I → K → T) (hp : ∀ b, F (v b ⊗ₜ[R] 1) = ∑ s, w s ⊗ₜ[R] P s b) (a : J) :
    F (c a ⊗ₜ[R] 1) = ∑ i, d i ⊗ₜ[R] (∑ b, C b a • ∑ s, B i s • P s b) := by
  have h (b : K) : F (v b ⊗ₜ[R] 1) = ∑ i, d i ⊗ₜ[R] (∑ s, B i s • P s b) := by
    rw [hp b]
    simp only [hw, TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul']
    rw [Finset.sum_comm]
  rw [hc a, TensorProduct.sum_tmul]
  simp only [← TensorProduct.smul_tmul', map_sum, map_smul, h, Finset.smul_sum,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  rw [Finset.sum_comm]

end HodgeAtoms
