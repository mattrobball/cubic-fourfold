module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.closed.one_form_wedge
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.closed.ext_deriv_wedge
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.closed.euler_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.closed.quotient_form
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Linear

public section

open MvPolynomial ContinuousAlternatingMap
open scoped ContDiff

namespace HodgeAtoms

/-- **The period lift is closed on the cone.** Let `F` be homogeneous of degree `d + 1` in `n + 2`
variables with `n = 2 d` (for example a cubic in six variables). At a zero `x` of `F` where the
gradient of `F` is not zero, the exterior derivative of the period lift is zero on vectors on which
the derivative of `F` is zero. -/
@[blueprint "nl_period_lift_closed"]
theorem extDeriv_periodLift_eq_zero {n d : ℕ} (hn : n = 2 * d) {F : MvPolynomial (Fin (n + 2)) ℂ}
    (hF : F.IsHomogeneous (d + 1)) (x : Fin (n + 2) → ℂ) (hx : ∃ i, eval x (pderiv i F) ≠ 0)
    (h0 : eval x F = 0) (v : Fin (n + 1) → Fin (n + 2) → ℂ)
    (hv : ∀ j, ∑ i, eval x (pderiv i F) * v j i = 0) :
    extDeriv (periodLift F) x v = 0 := by
  obtain ⟨ρ, hW, hρs, hρ, hρt⟩ := exists_quotient_form hF
  have hsx := hρs x hx
  have hd : DifferentiableAt ℝ ρ x := hsx.differentiableAt (by simp)
  have hhom : fderiv ℝ ρ x x = (-((n : ℝ) + 1)) • ρ x := by
    have hD : HasFDerivAt ρ (fderiv ℝ ρ x) ((1 : ℝ) • x) := by
      rw [one_smul]
      exact hd.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have h1 : HasDerivAt (fun t : ℝ => ρ (t • x)) (fderiv ℝ ρ x x) 1 :=
      hD.comp_hasDerivAt 1 hline
    have hp : HasDerivAt (fun t : ℝ => (t ^ (2 * d + 1))⁻¹) (-((n : ℝ) + 1)) 1 := by
      have := ((hasDerivAt_id (1 : ℝ)).fun_pow (2 * d + 1)).fun_inv (by simp)
      simpa [hn] using this
    refine h1.unique ((hp.smul_const (ρ x)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℝ))] with t ht
    exact hρt t ht x
  have hdρ : alternatizeUncurryFin ((fderiv ℝ (fun z => eval z F) x).smulRight (extDeriv ρ x)) =
      0 := by
    have h := extDeriv_fderiv_wedge (contDiff_eval_real F).contDiffAt hsx
    have hev : (fun y => alternatizeUncurryFin
        ((fderiv ℝ (fun z => eval z F) y).smulRight (ρ y))) =ᶠ[nhds x]
          extDeriv (fun z => (complexDetForm (n + 2)).curryLeft (dualVector F z)) := by
      filter_upwards [eventually_exists_pderiv_ne hx] with y hy using hρ y hy
    have hω : ContDiffAt ℝ ∞
        (fun z => (complexDetForm (n + 2)).curryLeft (dualVector F z)) x :=
      (complexDetForm (n + 2)).curryLeft.contDiff.contDiffAt.comp x (contDiffAt_dualVector F x hx)
    rw [hev.extDeriv_eq, extDeriv_extDeriv_apply hω (by simp)] at h
    exact neg_eq_zero.mp h.symm
  have hW' : periodLift F = fun y => (ρ y).curryLeft y := funext hW
  rw [hW', extDeriv_curryLeft_self hd hhom, _root_.neg_apply, curryLeft_apply_apply]
  refine neg_eq_zero.mpr (eq_zero_of_oneFormWedge_eq_zero hdρ (N := dualVector F x) ?_ ?_)
  · rw [fderiv_real_eval, sum_pderiv_mul_dualVector F x hx]
  · intro j
    rw [fderiv_real_eval]
    refine Fin.cases ?_ (fun j => ?_) j
    · have h := hF.sum_X_mul_pderiv
      have h' := congrArg (eval x) h
      simp only [_root_.map_sum, map_mul, eval_X, map_nsmul, h0, smul_zero] at h'
      simpa [mul_comm] using h'
    · simpa using hv j

end HodgeAtoms
