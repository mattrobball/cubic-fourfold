module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import all HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form

public section

namespace HodgeAtoms

/-- The definition of the period lift, as an equation. -/
theorem periodLift_eq {n : ℕ} (F : MvPolynomial (Fin (n + 2)) ℂ) (x : Fin (n + 2) → ℂ) :
    periodLift F x = ((1 / 2 : ℂ) •
      ((extDeriv (fun y => (complexDetForm (n + 2)).curryLeft (dualVector F y)) x).curryLeft
          (dualVector F x) -
        Complex.I •
          (extDeriv (fun y => (complexDetForm (n + 2)).curryLeft (dualVector F y)) x).curryLeft
            (Complex.I • dualVector F x))).curryLeft x := by
  rfl

end HodgeAtoms
