module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.Poly

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

/-- The monomial `λ⁻ᵃ Q^d` of `P`. -/
def polyMonomial (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) (a : ℕ) (d : Γ) :
    Poly Γ degx :=
  (AddMonoidAlgebra.single (a, d) (1 : ℂ) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx) :
    AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx)

















end HodgeAtoms.QRR
