module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section

namespace HodgeAtoms.QRR

/-- The complex coefficient of `λ⁻ᵏ` in the parameter `s_k` of the normalized inverse Euler class
of weight `α` for `α ≠ 0`, extended by zero at `α = 0` (where that parameter is otherwise
undefined): zero for `k = 0` (any `α`), `(-1)^k (k-1)! α⁻ᵏ` for `k ≥ 1` and `α ≠ 0`, and zero for
`α = 0` and `k ≥ 1` (in Lean because `((α : ℂ) ^ k)⁻¹` is zero when `α = 0`). -/
def twistParameter (α : ℤ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else (-1) ^ k * ((k - 1).factorial : ℂ) * ((α : ℂ) ^ k)⁻¹

end HodgeAtoms.QRR
