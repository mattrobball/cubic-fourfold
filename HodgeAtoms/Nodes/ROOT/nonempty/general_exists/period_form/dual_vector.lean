module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic

public section

open MvPolynomial

namespace HodgeAtoms

/-- The conjugate of the gradient of a complex polynomial `F` at `x`, divided by the square of the
length of the gradient. It is zero where the gradient is zero. Where the gradient is not zero, the
derivative of `F` at `x` takes the value `1` on it. -/
@[blueprint "nl_dual_vector"]
noncomputable def dualVector {ι : Type*} [Fintype ι] (F : MvPolynomial ι ℂ) (x : ι → ℂ) : ι → ℂ :=
  ((∑ j, ‖eval x (pderiv j F)‖ ^ 2 : ℝ) : ℂ)⁻¹ • star (fun i => eval x (pderiv i F))

end HodgeAtoms
