module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- The coefficient `((m + r / 2) z + s) / (r - 1)` in the recursion of the centre Gaussian is
`m α + β` with `(r - 1) α = z`. -/
@[blueprint "center_gaussian_recursion_form"]
theorem centerGaussian_recursion_form {R : Type*} [CommRing R] [Algebra ℂ R] (r : ℕ) (hr : 2 ≤ r)
    (z s : R) :
    ((((r : ℤ) - 1 : ℤ) : R) * (algebraMap ℂ R (1 / ((r : ℂ) - 1)) * z) = z) ∧
      ∀ m : ℤ, algebraMap ℂ R (((m : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) * z +
        algebraMap ℂ R (1 / ((r : ℂ) - 1)) * s =
          (m : R) * (algebraMap ℂ R (1 / ((r : ℂ) - 1)) * z) +
            (algebraMap ℂ R (((r : ℂ) / 2) / ((r : ℂ) - 1)) * z +
              algebraMap ℂ R (1 / ((r : ℂ) - 1)) * s) := by
  have hr1 : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show r ≠ 1 by omega))
  constructor
  · rw [← mul_assoc, ← map_intCast (algebraMap ℂ R), ← map_mul]
    have h : (((r : ℤ) - 1 : ℤ) : ℂ) * (1 / ((r : ℂ) - 1)) = 1 := by
      push_cast
      field_simp
    rw [h, map_one, one_mul]
  · intro m
    have h : algebraMap ℂ R (((m : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) =
        (m : R) * algebraMap ℂ R (1 / ((r : ℂ) - 1)) +
          algebraMap ℂ R (((r : ℂ) / 2) / ((r : ℂ) - 1)) := by
      rw [← map_intCast (algebraMap ℂ R), ← map_mul, ← map_add]
      congr 1
      ring
    rw [h]
    ring

end HodgeAtoms
