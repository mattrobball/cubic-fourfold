module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import all HodgeAtoms.Nodes.change.descendant_bulk_coefficient

public section

namespace HodgeAtoms

open scoped Classical

variable {D J : Type} [LinearOrder J] {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [DirectSum.GRing M]
  {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)] {F : Type} [TopologicalSpace F]
  [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]

/-- The value of `gradedProductCoefficient` as an explicit signed sum over the homogeneous
components of the second input. -/
theorem EquivariantConnection.gradedProductCoefficient_eq
    (pairing : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (bulkOdd : J → Bool) (bulk : J → DirectSum ℕ M)
    (correlator : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (aOdd : Bool) (a c : DirectSum ℕ M) (d : D) (m : J →₀ ℕ) :
    EquivariantConnection.gradedProductCoefficient pairing bulkOdd bulk correlator aOdd a c d m =
      ((-1 : ℤ) ^ (if aOdd then TauCeti.oddDegree (EquivariantConnection.parity bulkOdd) m else 0)) •
        pairing.symm (∑ k ∈ c.support,
          ((-1 : ℚ) ^ (if Odd k ∧ Odd
              (TauCeti.oddDegree (EquivariantConnection.parity bulkOdd) m) then 1 else 0)) •
            descendantBulkCoefficient bulkOdd m
              (fun word => correlator d 0 (a :: DirectSum.of M k (c k) :: word.map bulk))) := by
  unfold EquivariantConnection.gradedProductCoefficient
  rfl

end HodgeAtoms
