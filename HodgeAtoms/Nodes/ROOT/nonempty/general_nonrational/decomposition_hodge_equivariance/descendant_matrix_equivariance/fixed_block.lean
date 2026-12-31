module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Module.BigOperators

public section

namespace HodgeAtoms

/-- If a vector and its transform belong to the same embedded block of
independent columns, the submatrix of the action computes their coordinates. -/
theorem action_coordinates_of_embedded_basis
    {K J V H : Type} [Fintype K] [Fintype J] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H]
    (v : K → V) (hv : LinearIndependent ℂ v)
    (b : Module.Basis J ℂ H) (e : J → K) (he : Function.Injective e)
    (f : H →ₗ[ℂ] V) (hf : ∀ i, f (b i) = v (e i))
    (L : V →ₗ[ℂ] V) (U : Matrix K K ℂ) (hU : ∀ i, L (v i) = ∑ j, U j i • v j)
    (W : Matrix J J ℂ) (hW : ∀ i j, W i j = U (e i) (e j))
    (x y : H) (hx : L (f x) = f y) (i : J) :
    ∑ j, W i j * b.repr x j = b.repr y i := by
  classical
  have hfx (z : H) : f z = ∑ j, b.repr z j • v (e j) := by
    have h := congrArg f (b.sum_repr z)
    simp only [map_sum, map_smul, hf] at h
    exact h.symm
  have hcoord : (fun k => ∑ j, U k (e j) * b.repr x j) =
      (fun k => ∑ j, if e j = k then b.repr y j else 0) := by
    apply hv.fintypeLinearCombination_injective
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
    trans f y
    · conv_rhs => rw [← hx, hfx]
      simp only [map_sum, map_smul, hU, Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    · rw [hfx]
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset K))]
      exact Finset.sum_congr rfl fun j _ => by simp [ite_smul]
  simpa only [← hW, he.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
    congrFun hcoord (e i)

end HodgeAtoms
