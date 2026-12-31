module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

public section

namespace HodgeAtoms.Stack

/-- The basis vector of the symmetric algebra indexed by a finitely supported
multiplicity function is the product of the images of the basis vectors, each
raised to its multiplicity. -/
theorem symmetricAlgebra_basis_eq_prod
    {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (d : ι →₀ ℕ) :
    b.symmetricAlgebra d = d.prod fun i n => (SymmetricAlgebra.ι R M (b i)) ^ n := by
  apply (SymmetricAlgebra.equivMvPolynomial b).injective
  rw [Module.Basis.equivMvPolynomial_symmetricAlgebra_apply, MvPolynomial.monomial_eq,
    map_one, one_mul]
  simp only [Finsupp.prod, map_prod, map_pow, SymmetricAlgebra.equivMvPolynomial_ι_apply]

end HodgeAtoms.Stack
