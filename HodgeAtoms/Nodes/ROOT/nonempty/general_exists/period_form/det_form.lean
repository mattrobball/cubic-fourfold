module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix

public section

namespace HodgeAtoms

/-- The determinant of `n` vectors of `ℂⁿ`, as a continuous alternating map over the reals with
complex values. This is the form `dx₁ ∧ ⋯ ∧ dxₙ` of `ℂⁿ`. -/
@[blueprint "nl_complex_det_form"]
noncomputable def complexDetForm (n : ℕ) : (Fin n → ℂ) [⋀^Fin n]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.restrictScalars ℝ
    ({ (Matrix.detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ) with
      cont := Continuous.matrix_det continuous_id } : (Fin n → ℂ) [⋀^Fin n]→L[ℂ] ℂ)

end HodgeAtoms
