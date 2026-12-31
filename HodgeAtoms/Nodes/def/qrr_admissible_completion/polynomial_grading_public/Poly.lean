module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Internal

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ]

/-- The graded superalgebra `P = ℂ[λ⁻¹][Γ] ⊗_ℂ ℂ[x]`: the monoid algebra of `ℕ × Γ` (the monomial
at `(a, d)` is `λ⁻ᵃ Q^d`) tensored with the free super polynomial algebra on variables `x_j` of
degree `degx j`. -/
def Poly (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) : Type :=
  AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx

/-- The ring structure of `P`, that of the tensor product. -/
instance polyRing (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) : Ring (Poly Γ degx) :=
  inferInstanceAs (Ring (AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx))

/-- The `ℂ`-algebra structure of `P`, that of the tensor product. -/
instance polyAlgebra (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) :
    Algebra ℂ (Poly Γ degx) :=
  inferInstanceAs (Algebra ℂ (AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx))















end HodgeAtoms.QRR
