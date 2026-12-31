module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Dual.Defs

@[expose] public noncomputable section

namespace HodgeAtoms

/-- Coefficients of the genus-zero J-series, obtained by using the unit at the first
marking of the descendant fundamental solution and dualizing in the last marking. -/
@[blueprint "equivariant_genus_zero_j_function"]
def equivariantGenusZeroJFunction
    {A H D I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [LinearOrder I]
    (pairing : H ≃ₗ[A] Module.Dual A H) (unit : H) (insertion : I → H)
    (odd : I → Bool) (correlator : D → ℕ → List H → Module.Dual A H)
    (d : D) (m : I →₀ ℕ) (zPower : ℕ) : H := by
  classical
  exact match zPower with
    | 0 => if d = 0 ∧ m = 0 then unit else 0
    | k + 1 =>
      if d = 0 ∧ m = 0 then 0
      else pairing.symm (descendantBulkCoefficient odd m fun word =>
        correlator d k (unit :: word.map insertion))

end HodgeAtoms
