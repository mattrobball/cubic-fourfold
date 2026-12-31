module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power

@[expose] public section

namespace HodgeAtoms

/-- If a cup power is nonzero, then all of its earlier powers are nonzero. -/
@[blueprint "singular_power_nonzero_of_top"]
theorem singularPower_ne_zero_of_top {X : TopCat.{0}} {K : Type} [Field K]
    (x : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2)
    (n j : ℕ) (hj : j ≤ n)
    (hn : (singularCohomologyCupPower X x).1 n ≠ 0) :
    (singularCohomologyCupPower X x).1 j ≠ 0 := by
  intro hzero
  let H : ℕ → Type := fun d ↦
    X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d
  have h_of_j : DirectSum.of H (2 * j) ((singularCohomologyCupPower X x).1 j) = 0 := by
    rw [hzero, map_zero]
  have h_power_j : DirectSum.of H (2 * j) ((singularCohomologyCupPower X x).1 j) =
      DirectSum.of H 2 x ^ j :=
    (singularCohomologyCupPower X x).2.2.2.1 j
  have h_power_n : DirectSum.of H (2 * n) ((singularCohomologyCupPower X x).1 n) =
      DirectSum.of H 2 x ^ n :=
    (singularCohomologyCupPower X x).2.2.2.1 n
  have h_xj : DirectSum.of H 2 x ^ j = 0 := by
    rw [← h_power_j, h_of_j]
  have hsum : n = j + (n - j) := by omega
  have h_xn : DirectSum.of H 2 x ^ n = 0 := by
    rw [hsum, pow_add, h_xj, zero_mul]
  apply hn
  apply DirectSum.of_injective (β := H) (2 * n)
  rw [h_power_n, h_xn]
  simp

end HodgeAtoms
