module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.completed_algebra_and_subrings.finite_homogeneous_subring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.weighted_novikov

public section

namespace HodgeAtoms

/-- The variable series `single 0 X_v` lies in the subring of finite sums of weighted
homogeneous polynomial-coefficient Novikov series: it is a polynomial-coefficient series
homogeneous of weight `w v`. -/
theorem variable_mem_finiteHomogeneousSubring
    (M : Type*) [AddCommMonoid M] (V : Type*) [Fintype V] (K : Type*) [CommRing K]
    (e : M →+ ℝ) (g : M →+ ℤ) (w : V → ℤ) (v : V) :
    (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X v) : TauCeti.NovikovSeries
    (MvPowerSeries V K) M e) ∈ Classical.choose (finite_homogeneous_subring M V K e g w) := by
  classical
  refine mem_finiteHomogeneousSubring_of_weighted g w
    (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X v)) (w v) ?_ ?_
  · intro β
    by_cases hβ : β = 0
    · subst hβ
      rw [TauCeti.NovikovSeries.coeff_single_same]
      exact ⟨MvPolynomial.X v, by simp⟩
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hβ]
      exact ⟨0, map_zero _⟩
  · intro β I hne
    by_cases hβ : β = 0
    · subst hβ
      rw [TauCeti.NovikovSeries.coeff_single_same] at hne
      rw [MvPowerSeries.coeff_X] at hne
      split_ifs at hne with hI
      · rw [hI]
        simp [Finsupp.single_apply]
      · exact absurd rfl hne
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hβ] at hne
      simp at hne

end HodgeAtoms
