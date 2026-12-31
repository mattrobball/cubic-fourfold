module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_1
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.loopStageMul
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrExponent
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrTerm.api

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)
















theorem lmul_qrrExponent (n : ℕ) :
    (Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrExponent ω degx pos H weight ch n) :
        Module.End ℂ (LoopStage ω degx pos H n)) =
      ∑ k ∈ Finset.range (n + 1),
        Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrTerm ω degx pos H weight ch n k k) := by
  simp only [qrrExponent, map_sum]



theorem loopStageMul_mul_qrrTerm (n k e : ℕ) :
    loopStageMul ω degx pos H n 1 0 1 *
        Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrTerm ω degx pos H weight ch n k e) =
      Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrTerm ω degx pos H weight ch n k (e + 1)) := by
  simp only [lmul_qrrTerm, Finset.mul_sum, mul_smul_comm, loopStageMul_mul, zero_add, one_mul,
    add_comm 1 e]

theorem qrrTerm_mul_loopStageMul (n k e : ℕ) :
    Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrTerm ω degx pos H weight ch n k e) *
        loopStageMul ω degx pos H n 1 0 1 =
      Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrTerm ω degx pos H weight ch n k (e + 1)) := by
  simp only [lmul_qrrTerm, Finset.sum_mul, smul_mul_assoc, loopStageMul_mul, add_zero, mul_one]


theorem lmul_qrrExponent_pow_eq_zero (n : ℕ) :
    (Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrExponent ω degx pos H weight ch n) :
      Module.End ℂ (LoopStage ω degx pos H n)) ^ (n + 1) = 0 := by
  set Λ := loopStageMul (Γ := Γ) ω degx pos H n 1 0 1 with hΛ
  set E : Module.End ℂ (LoopStage ω degx pos H n) := ∑ k ∈ Finset.range (n + 1),
    Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrTerm ω degx pos H weight ch n k (k - 1)) with hE
  have hk : ∀ k, qrrTerm ω degx pos H weight ch n k (k - 1 + 1) =
      qrrTerm ω degx pos H weight ch n k k := by
    intro k
    rcases k with _ | k
    · rw [qrrTerm_zero, qrrTerm_zero]
    · rfl
  have h1 : (Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrExponent ω degx pos H weight ch n) :
      Module.End ℂ (LoopStage ω degx pos H n)) = Λ * E := by
    rw [lmul_qrrExponent, hE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [loopStageMul_mul_qrrTerm, hk]
  have h2 : Commute Λ E := by
    change Λ * E = E * Λ
    rw [hE, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [loopStageMul_mul_qrrTerm, qrrTerm_mul_loopStageMul]
  rw [h1, h2.mul_pow, hΛ, loopStageMul_pow, loopStageMul_eq_zero ω degx pos H n (n + 1) 0 1
    (Nat.lt_succ_self n), zero_mul]

theorem qrrExponent_pow_eq_zero (n : ℕ) : qrrExponent ω degx pos H weight ch n ^ (n + 1) = 0 := by
  have h := lmul_qrrExponent_pow_eq_zero ω degx pos H weight ch n
  rw [← map_pow] at h
  exact (mul_one _).symm.trans
    (congrArg (fun f : Module.End ℂ (LoopStage ω degx pos H n) => f 1) h)








variable [LinearOrder J] (degΓ : Γ →+ ℤ)


theorem qrrExponent_smul (n : ℕ) (a : coefficientRing degΓ ω degx pos)
    (t : LoopStage ω degx pos H n) :
    Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrExponent ω degx pos H weight ch n) (a • t) =
      a • Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrExponent ω degx pos H weight ch n) t := by
  have hc : ∀ (c : ℂ) (x : LoopStage ω degx pos H n), a • (c • x) = c • (a • x) := fun c x =>
    smul_comm (stageProjection degΓ ω degx pos n a) c x
  simp only [lmul_qrrExponent, lmul_qrrTerm, LinearMap.sum_apply, LinearMap.smul_apply,
    loopStageMul_smul, Finset.smul_sum, hc]



end HodgeAtoms.QRR
