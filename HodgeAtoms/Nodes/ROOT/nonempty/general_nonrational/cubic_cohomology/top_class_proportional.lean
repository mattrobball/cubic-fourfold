module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace HodgeAtoms

/-- In a one-dimensional vector space over a field `K`, if a `K`-linear functional `φ` satisfies
`φ u = c` and `φ v = 1`, then `u = c • v`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.top_class_proportional"]
theorem eq_smul_of_finrank_eq_one {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hfin : Module.finrank K V = 1) (φ : V →ₗ[K] K) (u v : V) (c : K)
    (hu : φ u = c) (hv : φ v = 1) :
    u = c • v := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv
    exact zero_ne_one hv
  obtain ⟨d, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv0).1 hfin u
  rw [map_smul, hv, smul_eq_mul, mul_one] at hu
  rw [hu]

end HodgeAtoms
