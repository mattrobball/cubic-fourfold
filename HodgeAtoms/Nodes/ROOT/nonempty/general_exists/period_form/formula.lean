module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.ext_deriv_contraction

public section

open MvPolynomial Matrix

namespace HodgeAtoms

/-- **Formula for the period lift.** Let `F` be homogeneous of positive degree and `x` a point where
the gradient of `F` is not zero. With `N` the dual vector field and `N'` its real derivative at `x`,
the value of the period lift on `v₀, …, vₖ` is
`det (½ (N' (N x) - i N' (i N x)), x, v) + ∑ⱼ (-1)ʲ det (N' vⱼ, N x, x, v without vⱼ)`. -/
@[blueprint "nl_period_lift_formula"]
theorem periodLift_apply {k d : ℕ} {F : MvPolynomial (Fin (k + 1 + 2)) ℂ}
    (hF : F.IsHomogeneous (d + 1)) (x : Fin (k + 1 + 2) → ℂ)
    (hx : ∃ i, eval x (pderiv i F) ≠ 0) (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) :
    periodLift F x v =
      complexDetForm (k + 1 + 2) (vecCons ((1 / 2 : ℂ) •
        (fderiv ℝ (dualVector F) x (dualVector F x) -
          Complex.I • fderiv ℝ (dualVector F) x (Complex.I • dualVector F x))) (vecCons x v)) +
      ∑ j : Fin (k + 1), (-1) ^ (j : ℕ) * complexDetForm (k + 1 + 2)
        (vecCons (fderiv ℝ (dualVector F) x (v j))
          (vecCons (dualVector F x) (vecCons x (j.removeNth v)))) := by
  have hN : DifferentiableAt ℝ (dualVector F) x :=
    (contDiffAt_dualVector (m := 1) F x hx).differentiableAt (by simp)
  have hzero : complexDetForm (k + 1 + 2)
      (vecCons (fderiv ℝ (dualVector F) x x) (vecCons (dualVector F x) v)) = 0 := by
    rw [fderiv_dualVector_self hF x hx, complexDetForm_vecCons_smul]
    rw [(complexDetForm (k + 1 + 2)).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp), mul_zero]
  have hI (j : Fin (k + 1)) : complexDetForm (k + 1 + 2)
      (vecCons (fderiv ℝ (dualVector F) x (v j))
        (vecCons (Complex.I • dualVector F x) (vecCons x (j.removeNth v)))) =
      Complex.I * complexDetForm (k + 1 + 2) (vecCons (fderiv ℝ (dualVector F) x (v j))
        (vecCons (dualVector F x) (vecCons x (j.removeNth v)))) :=
    complexDetForm_vecCons_vecCons_smul _ _ _ _
  have hfirst (p q : Fin (k + 1 + 2) → ℂ) (w : Fin (k + 1 + 1) → Fin (k + 1 + 2) → ℂ) :
      complexDetForm (k + 1 + 2) (vecCons ((1 / 2 : ℂ) • (p - Complex.I • q)) w) =
        (1 / 2 : ℂ) * (complexDetForm (k + 1 + 2) (vecCons p w) -
          Complex.I * complexDetForm (k + 1 + 2) (vecCons q w)) := by
    rw [complexDetForm_vecCons_smul, ← complexDetForm_vecCons_smul Complex.I q w]
    congr 1
    simp
  rw [periodLift_eq, hfirst]
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, _root_.smul_apply,
    _root_.sub_apply]
  rw [extDeriv_curryLeft_apply_vecCons _ hN, extDeriv_curryLeft_apply_vecCons _ hN, hzero,
    complexDetForm_vecCons_vecCons_smul, hzero]
  simp only [hI, zsmul_eq_mul, smul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    mul_left_comm _ Complex.I, ← Finset.mul_sum]
  generalize ∑ j : Fin (k + 1), (-1 : ℂ) ^ (j : ℕ) * complexDetForm (k + 1 + 2)
        (vecCons (fderiv ℝ (dualVector F) x (v j))
          (vecCons (dualVector F x) (vecCons x (j.removeNth v)))) = S
  linear_combination (-(1 / 2 : ℂ) * S) * Complex.I_sq

end HodgeAtoms
