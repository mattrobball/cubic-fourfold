module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector

public section

namespace HodgeAtoms

/-- Let `F` be a complex polynomial in `n + 2` variables, `N` its dual vector field and `D` the form
`dx₁ ∧ ⋯ ∧ dxₙ₊₂`. The period lift of `F` at `x` is the `n`-form obtained from the exterior
derivative of `ι_N D` by contraction first with the `(1,0)` part of `N x` and then with `x`. -/
@[blueprint "nl_period_lift"]
noncomputable def periodLift {n : ℕ} (F : MvPolynomial (Fin (n + 2)) ℂ) (x : Fin (n + 2) → ℂ) :
    (Fin (n + 2) → ℂ) [⋀^Fin n]→L[ℝ] ℂ :=
  ((1 / 2 : ℂ) •
    ((extDeriv (fun y => (complexDetForm (n + 2)).curryLeft (dualVector F y)) x).curryLeft
        (dualVector F x) -
      Complex.I •
        (extDeriv (fun y => (complexDetForm (n + 2)).curryLeft (dualVector F y)) x).curryLeft
          (Complex.I • dualVector F x))).curryLeft x

end HodgeAtoms
