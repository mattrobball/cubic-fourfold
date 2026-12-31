module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.graded_completion_identification.coefficient_ring
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

namespace HodgeAtoms

/-- The signed series ring with its central coefficient homomorphism and homogeneous pieces. -/
@[blueprint "signed_series_ring_data"]
noncomputable def signedSeriesRingData
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j) :
    Σ S : RingCat, {ι : R →+* S // ∀ r x, ι r * x = x * ι r} × (ℤ → AddSubgroup S) := by
  let F := signedCoefficientFamily pieces d ε hEven hParity
  let family := F.2.2.2.1
  letI : ∀ w, AddCommGroup (family w) := by
    dsimp only [family, F, signedCoefficientFamily]
    infer_instance
  let completion := gradedCompletionIdentification_coefficientRing pieces d ε hEven hParity
  letI : DirectSum.GRing family := completion.choose
  let scalars := completion.choose_spec.2.1
  exact ⟨RingCat.of (DirectSum ℤ family), ⟨scalars.choose, scalars.choose_spec.2⟩,
    fun w => (DirectSum.of family w).range⟩

end HodgeAtoms
