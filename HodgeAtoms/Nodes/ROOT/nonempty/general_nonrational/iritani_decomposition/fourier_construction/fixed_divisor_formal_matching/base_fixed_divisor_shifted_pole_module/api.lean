module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients

public section

namespace HodgeAtoms

open Classical

/-- Quantum multiplication by a homogeneous class introduces no new loop powers. -/
theorem EquivariantConnection.star_support_of_support
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {D J : Type} [LinearOrder J] [AddMonoid D] [Finset.HasAntidiagonal D]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (BorelCohomologyRing F ℂ)]
    (pairing : BorelCohomologyRing F ℂ ≃ₗ[A] Module.Dual A (BorelCohomologyRing F ℂ))
    (bulkDeg : J → ℕ)
    (bulk : ∀ j, (borelCohomology (ModuleCat.of ℂ ℂ) F (bulkDeg j) : Type))
    (correlator : D → ℕ → List (BorelCohomologyRing F ℂ) → Module.Dual A (BorelCohomologyRing F ℂ))
    (aDeg : ℕ) (a : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type))
    (f : EquivariantConnection.Family F D J)
    (s : Set ℕ) (hf : ∀ d m, ∀ k ∈ (f d m).support, k ∈ s) (d : D) (m : J →₀ ℕ) :
    ∀ k ∈ (EquivariantConnection.star pairing bulkDeg bulk correlator aDeg a f d m).support,
      k ∈ s := by
  intro k hk
  by_contra hn
  apply Polynomial.mem_support_iff.mp hk
  unfold EquivariantConnection.star EquivariantConnection.gradedStar
  split
  · rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro e _
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro w _
    rw [Polynomial.coeff_smul, Polynomial.coeff_sum, Polynomial.sum_def]
    suffices h : ∀ n ∈ (f e.1 w.1).support, n ≠ k by
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      apply smul_eq_zero_of_right
      exact Finset.sum_eq_zero fun n hmem => ite_eq_right (h n hmem)
    intro n hmem hnk
    exact hn (hnk ▸ hf _ _ n hmem)
  · exact Polynomial.coeff_zero _

end HodgeAtoms
