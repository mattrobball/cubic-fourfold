module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_0
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_2
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)


























theorem qrrStageOperator_eq_sum (hweight : ∀ α, weight α ≠ 0) (n : ℕ) :
    qrrStageOperator ω degx pos H weight ch hweight n = ∑ j ∈ Finset.range (n + 1),
      ((j.factorial : ℂ)⁻¹) • (Algebra.lmul ℂ (LoopStage ω degx pos H n)
        (qrrExponent ω degx pos H weight ch n) : Module.End ℂ (LoopStage ω degx pos H n)) ^ j := by
  rw [qrrStageOperator]
  exact lmul_exp_eq_sum ω degx pos H n (qrrExponent ω degx pos H weight ch n)
    (qrrExponent_pow_eq_zero ω degx pos H weight ch n)










end HodgeAtoms.QRR
