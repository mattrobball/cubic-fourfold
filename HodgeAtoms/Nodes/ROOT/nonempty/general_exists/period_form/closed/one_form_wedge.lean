module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.ext_deriv_contraction
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin

public section

open ContinuousAlternatingMap

namespace HodgeAtoms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value of the product of a one-form `l` and a form `β`. -/
theorem oneFormWedge_apply {m : ℕ} (l : E →L[ℝ] ℂ) (β : E [⋀^Fin m]→L[ℝ] ℂ)
    (v : Fin (m + 1) → E) :
    alternatizeUncurryFin (l.smulRight β) v =
      ∑ i : Fin (m + 1), (-1 : ℂ) ^ (i : ℕ) * (l (v i) * β (i.removeNth v)) := by
  rw [alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [zsmul_eq_mul]

/-- Contraction of the product of a one-form `l` and a form `β` with a vector `N`. -/
theorem oneFormWedge_vecCons {m : ℕ} (l : E →L[ℝ] ℂ) (β : E [⋀^Fin (m + 1)]→L[ℝ] ℂ) (N : E)
    (v : Fin (m + 1) → E) :
    alternatizeUncurryFin (l.smulRight β) (Matrix.vecCons N v) =
      l N * β v - alternatizeUncurryFin (l.smulRight (β.curryLeft N)) v := by
  rw [oneFormWedge_apply, oneFormWedge_apply, Fin.sum_univ_succ, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · have h0 : (0 : Fin (m + 1 + 1)).removeNth (Matrix.vecCons N v) = v := rfl
    erw [h0]
    simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [removeNth_succ_vecCons]
    simp [pow_succ]

/-- **Division by a one-form.** Let `l` be a complex valued one-form and `N`, `N'` vectors with
`l N = 1` and `l N' = i`. If `l ∧ β = 0`, then `β = l ∧ ½ (ι_N β - i ι_N' β)`. -/
@[blueprint "nl_one_form_division"]
theorem eq_oneFormWedge_of_wedge_eq_zero {m : ℕ} {l : E →L[ℝ] ℂ} {β : E [⋀^Fin (m + 1)]→L[ℝ] ℂ}
    (h : alternatizeUncurryFin (l.smulRight β) = 0) {N N' : E} (hN : l N = 1)
    (hN' : l N' = Complex.I) :
    alternatizeUncurryFin (l.smulRight ((1 / 2 : ℂ) •
      (β.curryLeft N - Complex.I • β.curryLeft N'))) = β := by
  ext v
  have h1 := oneFormWedge_vecCons l β N v
  have h2 := oneFormWedge_vecCons l β N' v
  rw [h, hN] at h1
  rw [h, hN'] at h2
  have h3 : alternatizeUncurryFin (l.smulRight ((1 / 2 : ℂ) •
      (β.curryLeft N - Complex.I • β.curryLeft N'))) v =
      (1 / 2 : ℂ) * (alternatizeUncurryFin (l.smulRight (β.curryLeft N)) v -
        Complex.I * alternatizeUncurryFin (l.smulRight (β.curryLeft N')) v) := by
    simp only [oneFormWedge_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [_root_.smul_apply, _root_.sub_apply, smul_eq_mul]
    ring
  rw [h3]
  simp only [_root_.zero_apply] at h1 h2
  linear_combination (1 / 2 : ℂ) * h1 - (Complex.I / 2) * h2 - (β v / 2) * Complex.I_sq

/-- If `l ∧ β = 0` for a one-form `l` with `l N = 1`, then `β` is zero on vectors on which `l` is
zero. -/
theorem eq_zero_of_oneFormWedge_eq_zero {m : ℕ} {l : E →L[ℝ] ℂ} {β : E [⋀^Fin (m + 1)]→L[ℝ] ℂ}
    (h : alternatizeUncurryFin (l.smulRight β) = 0) {N : E} (hN : l N = 1)
    {v : Fin (m + 1) → E} (hv : ∀ j, l (v j) = 0) : β v = 0 := by
  have h1 := oneFormWedge_vecCons l β N v
  rw [h, hN, oneFormWedge_apply] at h1
  simpa [hv] using h1.symm

end HodgeAtoms
