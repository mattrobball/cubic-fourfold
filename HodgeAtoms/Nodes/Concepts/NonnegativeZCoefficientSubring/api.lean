module

public import HodgeAtoms.Nodes.Concepts.NonnegativeZCoefficientSubring
import all HodgeAtoms.Nodes.Concepts.NonnegativeZCoefficientSubring
import Mathlib.RingTheory.LaurentSeries

public section

namespace HodgeAtoms.Nodes.Concepts

theorem nonnegativeZCoefficientSubring_def (R : Type*) [Ring R] :
    nonnegativeZCoefficientSubring R = (HahnSeries.ofPowerSeries ℤ R).range := by
  rfl

theorem mem_nonnegativeZCoefficientSubring_iff {R : Type*} [Ring R] {f : LaurentSeries R} :
    f ∈ nonnegativeZCoefficientSubring R ↔ ∀ k : ℤ, k < 0 → f.coeff k = 0 := by
  rw [nonnegativeZCoefficientSubring_def, RingHom.mem_range]
  refine ⟨?_, fun hf => ⟨PowerSeries.mk fun n => f.coeff n, ?_⟩⟩
  · rintro ⟨g, rfl⟩ k hk
    exact (PowerSeries.coeff_coe g k).trans (ite_eq_left hk)
  · ext k
    refine (PowerSeries.coeff_coe _ k).trans ?_
    split_ifs with hk
    · exact (hf k hk).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hk)]

end HodgeAtoms.Nodes.Concepts
