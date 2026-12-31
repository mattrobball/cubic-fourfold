module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient_public.fundamentalSolutionPolynomialCoefficient
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

public noncomputable section

namespace HodgeAtoms

/-- Coefficient of M(θ)p for a positive polynomial loop at every numerical
degree and primary bulk monomial of p. Scalar coordinates are on the left. -/
@[blueprint "fundamental_solution_tangent_coefficient"]
def fundamentalSolutionTangentCoefficient {A H D J I : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A))
    (d : D) (m : J →₀ ℕ) (i : ℤ) : H := by
  classical
  if ∀ j, bulkOdd j = true → m j ≤ 1 then
    exact ∑ degrees ∈ Finset.antidiagonal d, ∑ powers ∈ Finset.antidiagonal m,
      let word := powers.1.toMultiset.sort ++ powers.2.toMultiset.sort
      let sign := bulkKoszulSign (fun j => if bulkOdd j then 1 else 0) word.get
      sign • fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (p degrees.1 powers.1) degrees.2 powers.2 i
  else
    exact 0


end HodgeAtoms
