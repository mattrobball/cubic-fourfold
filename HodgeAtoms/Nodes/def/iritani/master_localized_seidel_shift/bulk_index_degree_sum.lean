module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api

public noncomputable section

namespace HodgeAtoms

/-- The degree sum of the bulk multi-index of a bulk monomial is its first bidegree. -/
theorem bulkIndexExponent_degree_sum (degree : {a : ℕ // 0 < a} → ℕ)
    (mb : (({a : {n : ℕ // 0 < n} // Even (degree a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (degree a)})) :
    2 * ((bulkIndexExponent (d := degree) mb).sum fun _ c => (c : ℤ)) -
      (bulkIndexExponent (d := degree) mb).sum (fun i c => (c : ℤ) * (degree i : ℤ)) =
    (CountableSuperPolynomialAlgebra.monomialBidegree degree mb).1 := by
  rw [← bulkIndexExponent_sum_degree (d := degree) mb]
  simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end HodgeAtoms
