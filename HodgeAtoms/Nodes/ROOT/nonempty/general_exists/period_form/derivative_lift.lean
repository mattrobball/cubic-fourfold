module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form

public section

open MvPolynomial Matrix

namespace HodgeAtoms

/-- The derivative at `t = 0` of the period lift of `F + t G` at `x` on the vectors `v`, plus the
exterior derivative at `x` of the period lift of `F` on the vector `-G(x) n(x)` followed by the
vectors `v`, where `n` is the dual vector of `F`. -/
@[blueprint "nl_period_derivative_lift"]
noncomputable def periodDerivativeLift {n : ℕ} (F G : MvPolynomial (Fin (n + 2)) ℂ)
    (x : Fin (n + 2) → ℂ) (v : Fin n → Fin (n + 2) → ℂ) : ℂ :=
  deriv (fun t : ℝ => periodLift (F + (t : ℂ) • G) x v) 0 +
    extDeriv (periodLift F) x (vecCons (-(eval x G) • dualVector F x) v)

/-- The formula that defines the lift of the derivative form. -/
theorem periodDerivativeLift_def {n : ℕ} (F G : MvPolynomial (Fin (n + 2)) ℂ)
    (x : Fin (n + 2) → ℂ) (v : Fin n → Fin (n + 2) → ℂ) :
    periodDerivativeLift F G x v = deriv (fun t : ℝ => periodLift (F + (t : ℂ) • G) x v) 0 +
      extDeriv (periodLift F) x (vecCons (-(eval x G) • dualVector F x) v) := by
  rw [periodDerivativeLift]

end HodgeAtoms
