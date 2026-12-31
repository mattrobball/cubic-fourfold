module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)


/-- Multiplication by `λ⁻ᵏ zᵖ φ` on the stage of the loop module. -/
def loopStageMul (n k : ℕ) (p : ℤ) (φ : H) : Module.End ℂ (LoopStage ω degx pos H n) :=
  Algebra.lmul ℂ (LoopStage ω degx pos H n)
    ((HahnSeries.single p (stageLambda ω degx pos n k) :
      LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] φ)


































end HodgeAtoms.QRR
