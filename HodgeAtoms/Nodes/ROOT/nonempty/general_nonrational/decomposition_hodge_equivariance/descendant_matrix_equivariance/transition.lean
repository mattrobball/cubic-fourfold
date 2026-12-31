module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Module.BigOperators

public section

namespace HodgeAtoms

/-- Compute the relation between the action on an independent family and the
action on a second family given by linear combinations of the first. -/
theorem reconstructed_transition_intertwines
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {K I : Type*} [Fintype K] [Fintype I]
    (f : V →ₗ[R] V) (v : K → V) (hv : LinearIndependent R v)
    (w : I → V) (C : Matrix K I R) (hC : ∀ i, w i = ∑ k, C k i • v k)
    (M : Matrix I I R) (U : Matrix K K R)
    (hw : ∀ i, f (w i) = ∑ j, M j i • w j)
    (hu : ∀ i, f (v i) = ∑ j, U j i • v j) :
    C * M = U * C := by
  classical
  refine Matrix.ext fun k i => ?_
  have h : (fun a => (C * M) a i) = (fun a => (U * C) a i) := by
    apply hv.fintypeLinearCombination_injective
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
    trans f (w i)
    · rw [hw]
      simp only [hC, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]
    · rw [hC]
      simp only [map_sum, map_smul, hu, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  exact congrFun h k

end HodgeAtoms
