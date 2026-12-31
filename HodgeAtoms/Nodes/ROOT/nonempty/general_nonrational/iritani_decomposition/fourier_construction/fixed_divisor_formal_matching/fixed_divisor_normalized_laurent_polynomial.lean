module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Combinatorics.Enumerative.Stirling

@[expose] public noncomputable section

namespace HodgeAtoms

/-- The finite Laurent polynomial after removing the divisor exponential. The
two finite sums give the polynomial and simple-pole contributions. -/
@[blueprint "fixed_divisor_normalized_laurent_polynomial"]
def fixedDivisorNormalizedLaurentPolynomial {R : Type*} [Ring R] (z : R)
    (p : Polynomial R) (a : ℕ+ →₀ R) : LaurentPolynomial R :=
  p.sum (fun j b => ∑ i ∈ Finset.range (j + 1),
    LaurentPolynomial.C (b * (Nat.stirlingSecond j i : R) * z ^ (j - i)) *
      LaurentPolynomial.T (i : ℤ)) +
  a.sum (fun k b => ∑ i ∈ Finset.range k.val,
    LaurentPolynomial.C (b * ((k.val - 1).descFactorial i : R) * (-z) ^ i) *
      LaurentPolynomial.T (-(i : ℤ) - 1))

end HodgeAtoms
