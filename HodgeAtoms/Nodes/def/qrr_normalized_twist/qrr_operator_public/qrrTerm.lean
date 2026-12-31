module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrCoefficient
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)












/-- The sum of the terms of the exponent of the QRR operator containing `λ⁻ᵏ`, with `λ⁻ᵏ` replaced by
`λ⁻ᵉ`, an element of the stage of the loop module. -/
def qrrTerm (n k e : ℕ) : LoopStage ω degx pos H n :=
  ∑ α, ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
    qrrCoefficient (weight α) k lm.2 •
      ((HahnSeries.single ((lm.2 : ℤ) - 1) (stageLambda ω degx pos n e) :
        LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] ch α lm.1)
























end HodgeAtoms.QRR
