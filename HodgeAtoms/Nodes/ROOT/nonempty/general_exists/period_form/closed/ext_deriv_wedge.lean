module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity

public section

open ContinuousAlternatingMap
open scoped ContDiff

namespace HodgeAtoms

/-- **The exterior derivative of `df ∧ α` is `-df ∧ dα`.** -/
@[blueprint "nl_extDeriv_df_wedge"]
theorem extDeriv_fderiv_wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {f : E → ℂ} {α : E → E [⋀^Fin m]→L[ℝ] ℂ} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hα : ContDiffAt ℝ ∞ α x) :
    extDeriv (fun y => alternatizeUncurryFin ((fderiv ℝ f y).smulRight (α y))) x =
      -alternatizeUncurryFin ((fderiv ℝ f x).smulRight (extDeriv α x)) := by
  have hdα : ContDiffAt ℝ ∞ (extDeriv α) x := TauCeti.contDiffAt_extDeriv hα (by simp)
  have hfα : ContDiffAt ℝ ∞ (f • α) x := hf.smul hα
  have hdfα : ContDiffAt ℝ ∞ (extDeriv (f • α)) x := TauCeti.contDiffAt_extDeriv hfα (by simp)
  have hev : (fun y => alternatizeUncurryFin ((fderiv ℝ f y).smulRight (α y))) =ᶠ[nhds x]
      extDeriv (f • α) - f • extDeriv α := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),
      (hα.of_le (m := 1) (by simp)).eventually (by simp)] with y hfy hαy
    rw [Pi.sub_apply, Pi.smul_apply', TauCeti.extDeriv_function_smul
      (hfy.differentiableAt (by simp)) (hαy.differentiableAt (by simp)), add_sub_cancel_left]
  rw [hev.extDeriv_eq, TauCeti.extDeriv_sub (hdfα.differentiableAt (by simp))
    ((hf.smul hdα).differentiableAt (by simp)), extDeriv_extDeriv_apply hfα (by simp),
    TauCeti.extDeriv_function_smul (hf.differentiableAt (by simp))
      (hdα.differentiableAt (by simp)), extDeriv_extDeriv_apply hα (by simp)]
  simp

end HodgeAtoms
