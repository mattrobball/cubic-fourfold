module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector
import all HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector

public section

open MvPolynomial

namespace HodgeAtoms

/-- The coordinates of the dual vector. -/
theorem dualVector_apply {ι : Type*} [Fintype ι] (F : MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) :
    dualVector F x i = ((∑ j, ‖eval x (pderiv j F)‖ ^ 2 : ℝ) : ℂ)⁻¹ *
      star (eval x (pderiv i F)) := by
  rfl

end HodgeAtoms
