module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkMonomialIndex

public section

open scoped TensorProduct

universe u


namespace HodgeAtoms




/-- The normal monomial `τ^I`: the generators in increasing order, each `τ^j` repeated `I j`
times (for admissible `I`). -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.normal_monomial"]
noncomputable def bulkNormalMonomial (R : Type*) [CommRing R] {J : Type*} [LinearOrder J] [Fintype J]
    (w : J → ℤ) (I : J → ℕ) : BulkSuperPolynomialAlgebra R w :=
  (MvPolynomial.basisMonomials {j : J // Even (w j)} R).tensorProduct
    (Finsupp.basisSingleOne (R := R) (ι := {j : J // Odd (w j)})).ExteriorAlgebra
    (bulkMonomialIndex w I)





end HodgeAtoms
