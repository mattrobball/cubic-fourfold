module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Basic.Complex.Basic

public section

open scoped TensorProduct

universe u


namespace HodgeAtoms



/-- The index of `τ^I` in the native tensor product basis: even exponents and the odd labels of
exponent one. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.monomial_index"]
noncomputable def bulkMonomialIndex {J : Type*} [LinearOrder J] [Fintype J] (w : J → ℤ)
    (I : J → ℕ) : ({j : J // Even (w j)} →₀ ℕ) × Finset {j : J // Odd (w j)} := by
  classical
  exact (Finsupp.equivFunOnFinite.symm fun e => I e.1, Finset.univ.filter fun o => I o.1 = 1)






end HodgeAtoms
