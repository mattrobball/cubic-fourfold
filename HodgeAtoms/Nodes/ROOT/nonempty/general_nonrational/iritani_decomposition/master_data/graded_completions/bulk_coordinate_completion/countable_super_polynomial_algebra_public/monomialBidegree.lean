module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

/-- The integer degree and mod-two parity of an ordered basis monomial. The
first coordinate sums the integer weight `2 - d(a)` over even exponents and odd
indices, while the second coordinate is the odd-index cardinality modulo two. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.monomial_bidegree"]
def HodgeAtoms.CountableSuperPolynomialAlgebra.monomialBidegree
    {ι : Type*} [LinearOrder ι] (d : ι → ℕ)
    (m : ({a : ι // Even (d a)} →₀ ℕ) × Finset {a : ι // Odd (d a)}) :
    ℤ × ZMod 2 :=
  (m.1.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) +
    m.2.sum (fun a => 2 - (d a.1 : ℤ)), (m.2.card : ZMod 2))


namespace HodgeAtoms.SuperPolynomialNative


end HodgeAtoms.SuperPolynomialNative
