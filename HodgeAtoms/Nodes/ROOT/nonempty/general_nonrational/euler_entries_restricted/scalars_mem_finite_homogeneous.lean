module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.completed_algebra_and_subrings.finite_homogeneous_subring

@[expose] public section

namespace HodgeAtoms

/-- The constants lie in the subring of finite sums of weighted homogeneous polynomial-coefficient
Novikov series: a constant is homogeneous of weight zero. -/
theorem algebraMap_mem_finiteHomogeneousSubring
    (M : Type*) [AddCommMonoid M] (V : Type*) [Fintype V] (K : Type*) [CommRing K]
    (e : M →+ ℝ) (g : M →+ ℤ) (w : V → ℤ) (a : K) :
    algebraMap K (TauCeti.NovikovSeries (MvPowerSeries V K) M e) a ∈
      Classical.choose (finite_homogeneous_subring M V K e g w) := by
  classical
  have hspec := Classical.choose_spec (finite_homogeneous_subring M V K e g w)
  refine (hspec.1 _).2 ⟨1, fun _ => algebraMap K _ a, fun _ => 0, fun _ => ⟨?_, ?_⟩, by simp⟩
  · intro β
    rw [TauCeti.NovikovSeries.algebraMap_apply]
    by_cases hβ : β = 0
    · subst hβ
      rw [TauCeti.NovikovSeries.coeff_single_same]
      exact ⟨MvPolynomial.C a, by simp [MvPowerSeries.algebraMap_apply]⟩
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hβ]
      exact ⟨0, map_zero _⟩
  · intro β J hne
    rw [TauCeti.NovikovSeries.algebraMap_apply] at hne
    by_cases hβ : β = 0
    · subst hβ
      rw [TauCeti.NovikovSeries.coeff_single_same] at hne
      have hJ : J = 0 := by
        by_contra hJ
        apply hne
        rw [MvPowerSeries.algebraMap_apply]
        exact MvPowerSeries.coeff_C_of_ne_zero hJ _
      simp [hJ]
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hβ] at hne
      simp at hne

end HodgeAtoms
