module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.TensorProduct.Maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree

@[expose] public section


/-- The `R`-span of ordered monomials of a fixed integer degree and
Koszul parity. The monomial basis is the tensor product of the polynomial
monomial basis and the exterior basis on odd generators. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.homogeneous_component"]
noncomputable def HodgeAtoms.CountableSuperPolynomialAlgebra.homogeneousComponent
    (R : Type*) [CommRing R] {ι : Type*} [LinearOrder ι] (d : ι → ℕ) (w : ℤ × ZMod 2) :
    Submodule R (TensorProduct R
      (MvPolynomial {a : ι // Even (d a)} R)
      (ExteriorAlgebra R ({a : ι // Odd (d a)} →₀ R))) :=
  let E := {a : ι // Even (d a)}
  let O := {a : ι // Odd (d a)}
  let b : Module.Basis ((E →₀ ℕ) × Finset O) R
      (TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) :=
    (MvPolynomial.basisMonomials E R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra
  Submodule.span R (b '' {m | monomialBidegree d m = w})

namespace HodgeAtoms.SuperPolynomialNative


end HodgeAtoms.SuperPolynomialNative
