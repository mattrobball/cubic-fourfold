module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.BigOperators

public section
namespace HodgeAtoms

theorem descendantMatrix_signed_action {J H : Type} [Fintype J] [AddCommGroup H] [Module ℂ H]
    (b : J → H) (g : H ≃ₗ[ℂ] H) (U : Matrix J J ℂ)
    (hU : ∀ j, g (b j) = ∑ i, U i j • b i)
    (s : J → ℂ) (hs : ∀ i j, U i j ≠ 0 → s i = s j) (c : J → ℂ) :
    g (∑ j, (s j * c j) • b j) = ∑ i, (s i * ∑ j, U i j * c j) • b i := by
  simp only [map_sum, map_smul, hU, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  by_cases h : U i j = 0
  · rw [h, mul_zero, zero_mul, mul_zero]
  rw [hs i j h, mul_assoc, mul_comm (c j)]

end HodgeAtoms
