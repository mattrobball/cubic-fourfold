module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.homogeneousComponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.homogeneousComponent
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree

public section

open scoped TensorProduct

/-- An ordered superpolynomial monomial has the weighted total degree and odd cardinality parity. -/
@[blueprint "countable_super_polynomial_monomial_bidegree_def"]
theorem HodgeAtoms.CountableSuperPolynomialAlgebra.monomialBidegree_def
    {ι : Type*} [LinearOrder ι] (d : ι → ℕ)
    (m : ({a : ι // Even (d a)} →₀ ℕ) × Finset {a : ι // Odd (d a)}) :
    type_of% (HodgeAtoms.CountableSuperPolynomialAlgebra.monomialBidegree.eq_def d m) :=
  HodgeAtoms.CountableSuperPolynomialAlgebra.monomialBidegree.eq_def d m

/-- The homogeneous component is the span of monomials of the given bidegree. -/
theorem HodgeAtoms.CountableSuperPolynomialAlgebra.homogeneousComponent_def
    (R : Type*) [CommRing R] {ι : Type*} [LinearOrder ι] (d : ι → ℕ) (w : ℤ × ZMod 2) :
    type_of% (HodgeAtoms.CountableSuperPolynomialAlgebra.homogeneousComponent.eq_def R d w) :=
  HodgeAtoms.CountableSuperPolynomialAlgebra.homogeneousComponent.eq_def R d w
