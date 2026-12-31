module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.loop_polynomials
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Logic.Small.Basic

@[expose] public noncomputable section

namespace HodgeAtoms.FormalLoop

universe u

variable {𝕜 : Type u} [CommRing 𝕜] {C : Type u} [AddCommGroup C] [Module 𝕜 C]
  (G : ℤ → Submodule 𝕜 C) (F : ℕ → Submodule 𝕜 C) (hF : Antitone F)
  {M : Type u} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
  {ι : Type u} (degι : ι → ℤ) (level : ι → ℕ)

/-- The joint filtration: the `n`th step consists of the loops whose coefficient of `Q^m x_i` lies
in the `n`th coefficient step whenever `energy m < n` and `level i < n`; at steps `n ≤ level i` that
index imposes no condition on the coefficient. -/
def loopFiltration (n : ℕ) : Submodule 𝕜 (LoopPolynomials C M ι) where
  carrier := {f | ∀ m i, energy m < n → level i < n → f m i ∈ F n}
  zero_mem' _ _ _ _ := Submodule.zero_mem _
  add_mem' hf hg m i hm hi := Submodule.add_mem _ (hf m i hm hi) (hg m i hm hi)
  smul_mem' c _ hf m i hm hi := Submodule.smul_mem _ c (hf m i hm hi)




end HodgeAtoms.FormalLoop
