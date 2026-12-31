module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.Poly

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR


/-- The variable `x_j` of `P`. -/
def polyVar (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) (j : J) : Poly Γ degx :=
  ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j :
    AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx)
















end HodgeAtoms.QRR
