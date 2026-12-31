module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Dual.Defs

@[expose] public noncomputable section

namespace HodgeAtoms

/-- Coefficients of the genus-zero descendant fundamental solution `M(τ)a`
(Iritani, arXiv:2307.13555v3, eq. (2.5)): the coefficient of `Q^d t^m z^(-j)` in
`M(τ)a` for a homogeneous input `a` of parity `aOdd`, with the coordinates collected
on the left. At `j = 0` it is `a` in the identity term `(d,m) = (0,0)`; at `j = k + 1`
it is the dual, in the last marking, of the bulk coefficient of
`⟨a, τ, …, τ, ψ^k ·⟩_{0,n+2,d}`, with the sign of moving the odd coordinates past `a`. -/
@[blueprint "genus_zero_fundamental_solution"]
def genusZeroFundamentalSolution
    {A H D I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [LinearOrder I]
    (pairing : H ≃ₗ[A] Module.Dual A H) (insertion : I → H)
    (odd : I → Bool) (correlator : D → ℕ → List H → Module.Dual A H)
    (a : H) (aOdd : Bool)
    (d : D) (m : I →₀ ℕ) (zPower : ℕ) : H := by
  classical
  let oddCount := m.toMultiset.toList.countP odd
  exact match zPower with
    | 0 => if d = 0 ∧ m = 0 then a else 0
    | k + 1 =>
      if d = 0 ∧ m = 0 then 0
      else ((-1 : A) ^ (if aOdd then oddCount else 0)) •
        pairing.symm (descendantBulkCoefficient odd m fun word =>
          correlator d k (a :: word.map insertion))

end HodgeAtoms
