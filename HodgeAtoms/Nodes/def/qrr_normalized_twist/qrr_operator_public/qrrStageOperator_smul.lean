module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_2
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator.api

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)































variable [LinearOrder J] (degΓ : Γ →+ ℤ)



theorem qrrStageOperator_smul (hweight : ∀ α, weight α ≠ 0) (n : ℕ) (a : coefficientRing degΓ ω degx pos)
    (t : LoopStage ω degx pos H n) :
    qrrStageOperator ω degx pos H weight ch hweight n (a • t) =
      a • qrrStageOperator ω degx pos H weight ch hweight n t := by
  have hc : ∀ (c : ℂ) (x : LoopStage ω degx pos H n), a • (c • x) = c • (a • x) := fun c x =>
    smul_comm (stageProjection degΓ ω degx pos n a) c x
  have hp : ∀ (j : ℕ) (x : LoopStage ω degx pos H n),
      ((Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrExponent ω degx pos H weight ch n) :
        Module.End ℂ (LoopStage ω degx pos H n)) ^ j) (a • x) =
      a • ((Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrExponent ω degx pos H weight ch n) :
        Module.End ℂ (LoopStage ω degx pos H n)) ^ j) x := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, qrrExponent_smul, ih]
  simp only [qrrStageOperator_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply, hp,
    Finset.smul_sum, hc]


end HodgeAtoms.QRR
