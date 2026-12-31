module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_1
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.loopStageMul
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrTerm
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.loopStageMul
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrTerm

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)















theorem lmul_qrrTerm (n k e : ℕ) :
    (Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrTerm ω degx pos H weight ch n k e) :
        Module.End ℂ (LoopStage ω degx pos H n)) =
      ∑ α, ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
        qrrCoefficient (weight α) k lm.2 •
          loopStageMul ω degx pos H n e ((lm.2 : ℤ) - 1) (ch α lm.1) := by
  simp only [qrrTerm, map_sum, map_smul, loopStageMul]


theorem qrrTerm_zero (n e : ℕ) : qrrTerm ω degx pos H weight ch n 0 e = 0 := by
  simp [qrrTerm, qrrCoefficient, twistParameter]

theorem qrrTerm_eq_zero (n k e : ℕ) (h : n < e) : qrrTerm ω degx pos H weight ch n k e = 0 := by
  simp [qrrTerm, stageLambda_eq_zero ω degx pos n e h]


















end HodgeAtoms.QRR
