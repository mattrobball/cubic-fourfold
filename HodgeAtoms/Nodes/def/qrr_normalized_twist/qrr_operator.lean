module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopTransition
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_1
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_2
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.loopStageMul
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrTerm.api

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)










theorem loopTransition_loopStageMul (n k : ℕ) (p : ℤ) (φ : H)
    (t : LoopStage ω degx pos H (n + 1)) :
    loopTransition ω degx pos H n (loopStageMul ω degx pos H (n + 1) k p φ t) =
      loopStageMul ω degx pos H n k p φ (loopTransition ω degx pos H n t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul f ψ =>
    rw [loopStageMul_tmul]
    simp only [loopTransition, TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
    rw [loopStageMul_tmul]
    congr 1
    ext j
    simp only [laurentTransition, LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.map_coeff]
    rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, map_mul]
    rfl

















theorem loopTransition_qrrTerm (n k e : ℕ) (t : LoopStage ω degx pos H (n + 1)) :
    loopTransition ω degx pos H n (Algebra.lmul ℂ (LoopStage ω degx pos H (n + 1))
        (qrrTerm ω degx pos H weight ch (n + 1) k e) t) =
      Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrTerm ω degx pos H weight ch n k e)
        (loopTransition ω degx pos H n t) := by
  simp only [lmul_qrrTerm, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    loopTransition_loopStageMul]

theorem loopTransition_qrrExponent (n : ℕ) (t : LoopStage ω degx pos H (n + 1)) :
    loopTransition ω degx pos H n (Algebra.lmul ℂ (LoopStage ω degx pos H (n + 1))
        (qrrExponent ω degx pos H weight ch (n + 1)) t) =
      Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrExponent ω degx pos H weight ch n)
        (loopTransition ω degx pos H n t) := by
  rw [lmul_qrrExponent, lmul_qrrExponent, Finset.sum_range_succ, LinearMap.add_apply, map_add,
    loopTransition_qrrTerm, qrrTerm_eq_zero ω degx pos H weight ch n (n + 1) (n + 1)
      (Nat.lt_succ_self n), map_zero, LinearMap.zero_apply, add_zero]
  simp only [LinearMap.sum_apply, map_sum, loopTransition_qrrTerm]

theorem loopTransition_qrrExponent_pow (n j : ℕ) (t : LoopStage ω degx pos H (n + 1)) :
    loopTransition ω degx pos H n (((Algebra.lmul ℂ (LoopStage ω degx pos H (n + 1))
        (qrrExponent ω degx pos H weight ch (n + 1)) :
          Module.End ℂ (LoopStage ω degx pos H (n + 1))) ^ j) t) =
      ((Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrExponent ω degx pos H weight ch n) :
        Module.End ℂ (LoopStage ω degx pos H n)) ^ j) (loopTransition ω degx pos H n t) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      loopTransition_qrrExponent]

theorem loopTransition_qrrStageOperator (hweight : ∀ α, weight α ≠ 0) (n : ℕ) (t : LoopStage ω degx pos H (n + 1)) :
    loopTransition ω degx pos H n (qrrStageOperator ω degx pos H weight ch hweight (n + 1) t) =
      qrrStageOperator ω degx pos H weight ch hweight n (loopTransition ω degx pos H n t) := by
  rw [qrrStageOperator_eq_sum, qrrStageOperator_eq_sum, Finset.sum_range_succ,
    LinearMap.add_apply, map_add]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    loopTransition_qrrExponent_pow, lmul_qrrExponent_pow_eq_zero, LinearMap.zero_apply, smul_zero,
    add_zero]

variable [LinearOrder J] (degΓ : Γ →+ ℤ)




theorem stageLambda_mem (n k : ℕ) :
    stageLambda ω degx pos n k ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) (-2 * (k : ℤ)) := by
  have h := polyMonomial_mem degx degΓ k (0 : Γ)
  rw [map_zero, add_zero] at h
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ h

end HodgeAtoms.QRR
