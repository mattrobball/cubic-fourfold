module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.connection_coefficients
public import Mathlib.RingTheory.TensorProduct.Free

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Read a tensor `a ⊗ h` in `A ⊗ H` first through the `A`-basis `1 ⊗ b i` and then through
`comm.symm`: the resulting `H ⊗ A` coefficient family has the same `e`-images as the `b`-basis
expansion with the `A`-coefficients evaluated by `c`. -/
theorem tensorCoefficient_comm_basis
    {A H HY : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup HY] [Module ℂ HY]
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ H) (e : H →ₗ[ℂ] HY) (c : A →ₗ[ℂ] ℂ)
    (f : A ⊗[ℂ] H) :
    tensorCoefficient e c ((TensorProduct.comm ℂ H A).symm f) =
      ∑ i, c ((Algebra.TensorProduct.basis A b).repr f i) • e (b i) := by
  classical
  let bA := Algebra.TensorProduct.basis A b
  have hsum : f = ∑ i, (bA.repr f i) ⊗ₜ[ℂ] b i := by
    conv_lhs => rw [← bA.sum_repr f]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Algebra.TensorProduct.basis_repr_symm_apply' (b := b) (bA.repr f i) i
  have hf : tensorCoefficient e c ((TensorProduct.comm ℂ H A).symm f) =
      tensorCoefficient e c ((TensorProduct.comm ℂ H A).symm
        (∑ i, (bA.repr f i) ⊗ₜ[ℂ] b i)) := by
    conv_lhs => rw [hsum]
  rw [hf]
  calc tensorCoefficient e c ((TensorProduct.comm ℂ H A).symm
        (∑ i, (bA.repr f i) ⊗ₜ[ℂ] b i))
      = tensorCoefficient e c (∑ i, b i ⊗ₜ[ℂ] (bA.repr f i)) := by
        congr 1
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.comm_symm_tmul]
    _ = ∑ i, c (bA.repr f i) • e (b i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tensorCoefficient_tmul]

end HodgeAtoms
