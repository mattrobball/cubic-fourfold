module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
public import Mathlib.Algebra.Star.Basic

@[expose] public noncomputable section

namespace HodgeAtoms.FormalLoop

variable {𝕜 : Type} [CommRing 𝕜] {C : Type} [AddCommGroup C] [Module 𝕜 C]
  (G : ℤ → Submodule 𝕜 C) (F : ℕ → Submodule 𝕜 C) (hF : Antitone F)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
  {ι : Type} (degι : ι → ℤ) (level : ι → ℕ)




/-- The level of `z^k` in the negative Laurent completion: `z^(-k-1)` lies in the filtration steps
`n ≤ k`, and nonnegative powers of `z` are not truncated. -/
def laurentLevel (k : ℤ) : ℕ := (-k - 1).toNat

end HodgeAtoms.FormalLoop
