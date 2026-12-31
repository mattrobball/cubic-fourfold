module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient

public section

namespace HodgeAtoms

/-- The signed bulk coefficient at a total degree different from the
homogeneous grade of a series vanishes. -/
theorem zBulkSeriesCoefficient_eq_zero_of_mem
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    {v w : ℤ} (hvw : v ≠ w) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1)
    {x : (zBulkSeriesRing pieces d ε hEven hParity).1.1}
    (hx : x ∈ (zBulkSeriesRing pieces d ε hEven hParity).1.2.2 v) :
    zBulkSeriesCoefficient pieces d ε hEven hParity w I hI x = 0 := by
  obtain ⟨a, ha⟩ := hx
  rw [← ha]
  have hZParity : ∀ j : WithBot J,
      ((Option.elim j 2 d : ℤ) : ZMod 2) = Option.elim j 0 ε := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  let zDegree : WithBot J → ℤ := fun j => Option.elim j 2 d
  let zParity : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  let F := signedCoefficientFamily pieces zDegree zParity hEven hZParity
  letI : ∀ w : ℤ, AddCommGroup (F.2.2.2.1 w) := by
    intro v
    change AddCommGroup (∀ K : ↥F.2.2.1,
      ↥(pieces (v - Finsupp.weight zDegree K.1)))
    exact @Pi.addCommGroup _ _ fun _ => Submodule.addCommGroup _
  show ((DirectSum.of _ v a) w ⟨I, hI⟩ : R) = 0
  rw [DirectSum.of_eq_of_ne v w a (Ne.symm hvw)]
  rfl

end HodgeAtoms
