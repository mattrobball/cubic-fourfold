module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_class
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.LoopStage

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)











/-- The coefficient of the term `(α, l, m)` of the exponent of the QRR operator. -/
def qrrCoefficient (α : ℤ) (k m : ℕ) : ℂ :=
  twistParameter α k * (bernoulli m : ℂ) / (m.factorial : ℂ) * (-1) ^ (m + 1)

























end HodgeAtoms.QRR
