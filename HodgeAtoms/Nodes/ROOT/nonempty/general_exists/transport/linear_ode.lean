module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.ODE.ExistUnique

public section

open Set

namespace HodgeAtoms

/-- A complex function `f` on an open interval with `f' = k f`, for a bounded function `k`, that is
zero at one point is zero everywhere. -/
@[blueprint "nl_linear_ode_zero"]
theorem eq_zero_of_hasDerivAt_mul {a b K : ℝ} {f k : ℝ → ℂ}
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (k t * f t) t) (hk : ∀ t ∈ Ioo a b, ‖k t‖ ≤ K)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (h0 : f s = 0) : f t = 0 := by
  have h := ODE_solution_unique_of_mem_Ioo (v := fun t z => k t * z) (s := fun _ => univ)
    (K := K.toNNReal) (f := f) (g := fun _ => (0 : ℂ)) (a := a) (b := b) (t₀ := s)
    (fun t ht => by
      refine (LipschitzWith.of_dist_le_mul fun z w => ?_).lipschitzOnWith
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hk t ht).trans (Real.le_coe_toNNReal K))
        (norm_nonneg _))
    hs (fun t ht => ⟨hf t ht, mem_univ _⟩)
    (fun t _ => ⟨by simpa using hasDerivAt_const t (0 : ℂ), mem_univ _⟩) h0
  exact h ht

end HodgeAtoms
