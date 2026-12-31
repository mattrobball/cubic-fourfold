module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Internal
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.PolyIndex

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddMonoid Γ]






/-- The degree of a basis monomial: `deg λ⁻¹ = -2`, `deg Q^d = degΓ d` and `deg x_j = degx j`. -/
def polyDegree (degΓ : Γ →+ ℤ) (degx : J → ℤ) (i : PolyIndex Γ degx) : ℤ :=
  -2 * (i.1.1 : ℤ) + degΓ i.1.2 + i.2.1.sum (fun j n => (n : ℤ) * degx j) + ∑ j ∈ i.2.2, degx j












end HodgeAtoms.QRR
