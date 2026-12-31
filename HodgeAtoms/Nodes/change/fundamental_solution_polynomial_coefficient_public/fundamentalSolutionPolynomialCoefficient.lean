module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution

@[expose] public noncomputable section

namespace HodgeAtoms

variable {A H D J I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)

/-- Coefficient of the descendant fundamental solution applied to a polynomial
positive-loop input, in its given homogeneous directions. -/
@[blueprint "fundamental_solution_polynomial_coefficient"]
def fundamentalSolutionPolynomialCoefficient (p : (I × ℕ) →₀ A)
    (d : D) (m : J →₀ ℕ) (i : ℤ) : H :=
  p.sum fun term c =>
    if i ≤ term.2 then
      c • genusZeroFundamentalSolution pairing bulk bulkOdd correlator (basis term.1)
        (basisOdd term.1) d m ((term.2 : ℤ) - i).toNat
    else 0


end HodgeAtoms
