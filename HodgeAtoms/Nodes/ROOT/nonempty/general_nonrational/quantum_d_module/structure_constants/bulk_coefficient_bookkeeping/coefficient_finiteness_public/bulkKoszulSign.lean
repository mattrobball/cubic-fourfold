module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open scoped TensorProduct

universe u


namespace HodgeAtoms






/-- The Koszul sign of sorting `τ^{ℓ₁} ⋯ τ^{ℓₘ}`: `-1` to the number of pairs `a < b` of odd
labels with `ℓ b < ℓ a`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.koszul_sign"]
def bulkKoszulSign {J : Type*} [LinearOrder J] (w : J → ℤ) {m : ℕ} (ℓ : Fin m → J) : ℤ :=
  (-1) ^ (∑ a : Fin m, ∑ b : Fin m,
    if a < b ∧ Odd (w (ℓ a)) ∧ Odd (w (ℓ b)) ∧ ℓ b < ℓ a then 1 else 0)



end HodgeAtoms
