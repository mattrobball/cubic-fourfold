module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrExponent

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)














/-- The QRR operator on the stage `P / I_(n+1)`: multiplication by the exponential of its exponent,
which is nilpotent since every term contains a positive power of `λ⁻¹`. The weights are nonzero:
the parameters `s_k = (-1)^k (k-1)! (αλ)⁻ᵏ` involve `α⁻ᵏ` and are undefined at weight zero. -/
def qrrStageOperator (hweight : ∀ α, weight α ≠ 0) (n : ℕ) : Module.End ℂ (LoopStage ω degx pos H n) :=
  letI : Module ℚ (LoopStage ω degx pos H n) := Module.compHom _ (algebraMap ℚ ℂ)
  Algebra.lmul ℂ (LoopStage ω degx pos H n)
    (IsNilpotent.exp (qrrExponent ω degx pos H weight ch n))






















end HodgeAtoms.QRR
