module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open scoped TensorProduct

universe u


namespace HodgeAtoms

/-- The superpolynomial algebra over `R` on generators `τ^j` of parity `w j mod 2`: a
polynomial ring on the even labels tensored with an exterior algebra on the odd labels. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.super_polynomial_algebra"]
abbrev BulkSuperPolynomialAlgebra (R : Type*) [CommRing R] {J : Type*} (w : J → ℤ) :=
  MvPolynomial {j : J // Even (w j)} R ⊗[R] ExteriorAlgebra R ({j : J // Odd (w j)} →₀ R)








end HodgeAtoms
