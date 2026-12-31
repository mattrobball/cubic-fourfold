module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.UniformSpace.Cauchy


@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings


local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- Extract the scalar-ring coefficient at a curve and bulk monomial. -/
@[blueprint "cone_tensor_coefficient"]
noncomputable def coneTensorCoefficient
    {R : Type*} [CommRing R]
    {S : Type*} [AddCommGroup S] [Module R S]
    {M : Type*} [AddCommMonoid M] (d : {a : ℕ // 0 < a} → ℕ)
    (q : M) (mb : BulkIndex[d]) :
    ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) →ₗ[R] S := by
  classical
  let curve : AddMonoidAlgebra R M →ₗ[R] R :=
    (Finsupp.lapply q).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra
  let bulk := (Finsupp.lapply mb).comp B.repr.toLinearMap
  exact (TensorProduct.rid R S).toLinearMap.comp
    ((TensorProduct.rid R (S ⊗[R] R)).toLinearMap.comp
      (TensorProduct.map (TensorProduct.map LinearMap.id curve) bulk))



end HodgeAtoms.BlowupCoefficientRings
