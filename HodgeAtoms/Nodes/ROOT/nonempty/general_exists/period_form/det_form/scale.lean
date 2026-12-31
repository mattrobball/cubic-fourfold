module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.api
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

namespace HodgeAtoms

/-- Multiplying the arguments of the determinant form by complex numbers multiplies the value by
their product. -/
@[blueprint "nl_complex_det_form_scale"]
theorem complexDetForm_smul_rows {n : ℕ} (c : Fin n → ℂ) (v : Fin n → Fin n → ℂ) :
    complexDetForm n (fun i => c i • v i) = (∏ i, c i) * complexDetForm n v := by
  rw [complexDetForm_apply, complexDetForm_apply, ← Matrix.det_mul_column]
  rfl

/-- The determinant form is zero when one argument is a complex multiple of another one. -/
theorem complexDetForm_eq_zero_of_smul {n : ℕ} {v : Fin n → Fin n → ℂ} {i j : Fin n} (hij : i ≠ j)
    {c : ℂ} (h : v i = c • v j) : complexDetForm n v = 0 := by
  have hv : v = Function.update v i (c • v j) := by rw [← h, Function.update_eq_self]
  rw [hv, complexDetForm_update_smul]
  rw [(complexDetForm n).map_eq_zero_of_eq _ (i := i) (j := j) _ hij, mul_zero]
  rw [Function.update_self, Function.update_of_ne hij.symm]

end HodgeAtoms
