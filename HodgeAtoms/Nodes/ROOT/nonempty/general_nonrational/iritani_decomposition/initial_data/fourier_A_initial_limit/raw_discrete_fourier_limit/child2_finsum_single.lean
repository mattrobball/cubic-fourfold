module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Basic

public section

open scoped BigOperators

namespace HodgeAtoms

open scoped Classical in
/-- A finsum over pairs `(d, k)` of the term that is `φ (mode d m k)` when
`coord d + k • step = 0` and `0` otherwise collapses to `φ (mode 0 m 0)`, provided
only `(0, 0)` can satisfy the coordinate equation and `coord 0 = 0`. -/
theorem finsum_ite_coord_add_smul_eq_zero {D L M A B : Type*} [Zero D] [AddCommGroup L]
    [AddCommMonoid B] (coord : D → L) (step : L) (mode : D → M → ℤ → A) (φ : A → B)
    (m : M) (hcoord0 : coord 0 = 0)
    (hcond : ∀ u : D × ℤ, coord u.1 + u.2 • step = 0 → u = (0, 0)) :
    (∑ᶠ u : D × ℤ, if coord u.1 + u.2 • step = 0 then φ (mode u.1 m u.2) else 0) =
      φ (mode 0 m 0) := by
  refine (finsum_eq_single _ (0, 0) ?_).trans ?_
  · intro u hu
    rw [ite_eq_right (fun h => hu (hcond u h))]
  · rw [ite_eq_left (by simp [hcoord0])]

end HodgeAtoms
