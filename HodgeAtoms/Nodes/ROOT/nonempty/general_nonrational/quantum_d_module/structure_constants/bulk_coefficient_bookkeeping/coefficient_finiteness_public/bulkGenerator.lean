module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness

@[expose] public section

open scoped TensorProduct

universe u


namespace HodgeAtoms


/-- The generator `τ^j`: the polynomial variable if `w j` is even, else the exterior generator. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.generator"]
noncomputable def bulkGenerator (R : Type*) [CommRing R] {J : Type*} (w : J → ℤ) (j : J) : BulkSuperPolynomialAlgebra R w :=
  if h : Even (w j) then MvPolynomial.X ⟨j, h⟩ ⊗ₜ[R] 1
  else 1 ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single ⟨j, Int.not_even_iff_odd.mp h⟩ (1 : R))







end HodgeAtoms
