module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight

public section

namespace HodgeAtoms

/-- The degree equation of a Fourier chart, restricted to a finite slice: a nonzero component of
the restricted primary coefficient satisfies the equation with the weights of the slice
variables. -/
theorem FourierChartFactors.restriction_primary_degree {F L J K : Type} [TopologicalSpace F]
    {cone : Set L} {weight : L → ℤ} {bulkWeight : J → ℤ}
    (Q : FourierChartFactors F L J cone weight bulkWeight)
    [Fintype K] [LinearOrder K] [LinearOrder J] (parity : K → ZMod 2) (c : K → J →₀ ℂ)
    (wK : K → ℤ) (hc : ∀ α j, c α j ≠ 0 → bulkWeight j = wK α) (l : L) (n : K →₀ ℕ) (q : ℕ)
    (h : (finiteSliceRestrictionCoefficient parity c (Q.primary l) n) q ≠ 0) :
    (q : ℤ) + weight l + n.sum (fun α e => (e : ℤ) * wK α) = 2 := by
  classical
  obtain ⟨mu, h1, h2⟩ := finiteSliceRestrictionCoefficient_exists_term_weight
    (DirectSum.component ℂ ℕ _ q) parity c (Q.primary l) n bulkWeight wK hc h
  rw [← h2]
  exact Q.primary_degree l mu q h1

end HodgeAtoms
