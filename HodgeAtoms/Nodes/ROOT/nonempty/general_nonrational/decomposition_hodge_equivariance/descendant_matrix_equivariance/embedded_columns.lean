module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Module.BigOperators

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.fixed_block

public section

namespace HodgeAtoms

/-- If a linear action intertwines an embedded basis block with a given
operator, the restricted matrix gives the columns of the action. -/
theorem action_columns_of_embedded_basis
    {K J V H : Type} [Fintype K] [Fintype J] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H]
    (v : K → V) (hv : LinearIndependent ℂ v)
    (b : Module.Basis J ℂ H) (e : J → K) (he : Function.Injective e)
    (f : H →ₗ[ℂ] V) (hf : ∀ i, f (b i) = v (e i))
    (L : V →ₗ[ℂ] V) (U : Matrix K K ℂ) (hU : ∀ i, L (v i) = ∑ j, U j i • v j)
    (W : Matrix J J ℂ) (hW : ∀ i j, W i j = U (e i) (e j))
    (g : H ≃ₗ[ℂ] H) (hg : ∀ x, L (f x) = f (g x)) (j : J) :
    g (b j) = ∑ i, W i j • b i := by
  classical
  refine (b.sum_repr (g (b j))).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  have hi := action_coordinates_of_embedded_basis v hv b e he f hf L U hU W hW
    (b j) (g (b j)) (hg (b j)) i
  have h : W i j = b.repr (g (b j)) i := by
    simpa [Module.Basis.repr_self, Finsupp.single_apply] using hi
  rw [h]

end HodgeAtoms
