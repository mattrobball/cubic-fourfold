module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.LoopStage
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)

/-- The class of `λ⁻ᵏ` in the stage. -/
def stageLambda (n k : ℕ) : Stage ω degx pos n := Ideal.Quotient.mk _ (polyMonomial Γ degx k 0)



































end HodgeAtoms.QRR
