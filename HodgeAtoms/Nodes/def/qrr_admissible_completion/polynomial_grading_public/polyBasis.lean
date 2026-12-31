module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Internal
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.Poly
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.PolyIndex

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ]





/-- The monomial basis of `P`: `λ⁻ᵃ Q^d` times the ordered monomials of the super polynomial
algebra. -/
def polyBasis (Γ : Type) [AddCommMonoid Γ] {J : Type} [LinearOrder J] (degx : J → ℤ) :
    Module.Basis (PolyIndex Γ degx) ℂ (Poly Γ degx) :=
  (AddMonoidAlgebra.basis (ℕ × Γ) ℂ).tensorProduct
    ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra)













end HodgeAtoms.QRR
