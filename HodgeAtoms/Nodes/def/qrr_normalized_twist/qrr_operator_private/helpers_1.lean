module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.loopStageMul
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda.api

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)






theorem stageLambda_eq_zero (n k : ℕ) (h : n < k) :
    stageLambda (Γ := Γ) ω degx pos n k = 0 := by
  have h1 : stageLambda (Γ := Γ) ω degx pos n (n + 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.subset_span (Or.inl rfl))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show n + j + 1 = j + (n + 1) by omega, ← stageLambda_mul, h1, mul_zero]

theorem loopStageMul_tmul (n k : ℕ) (p : ℤ) (φ : H) (f : LaurentSeries (Stage ω degx pos n))
    (ψ : H) :
    loopStageMul ω degx pos H n k p φ (f ⊗ₜ[ℂ] ψ) =
      (HahnSeries.single p (stageLambda ω degx pos n k) * f) ⊗ₜ[ℂ] (φ * ψ) := by
  let _ : SMulCommClass ℂ (LaurentSeries (Stage ω degx pos n))
      (LaurentSeries (Stage ω degx pos n)) := ⟨fun c f g => (Algebra.mul_smul_comm c f g).symm⟩
  let _ : IsScalarTower ℂ (LaurentSeries (Stage ω degx pos n))
      (LaurentSeries (Stage ω degx pos n)) := ⟨fun c f g => Algebra.smul_mul_assoc c f g⟩
  exact Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

theorem loopStageMul_mul (n j k : ℕ) (p q : ℤ) (φ ψ : H) :
    loopStageMul (Γ := Γ) ω degx pos H n j p φ * loopStageMul ω degx pos H n k q ψ =
      loopStageMul ω degx pos H n (j + k) (p + q) (φ * ψ) := by
  refine TensorProduct.ext' fun f θ => ?_
  rw [mul_apply_eq_comp, loopStageMul_tmul, loopStageMul_tmul, loopStageMul_tmul, ← mul_assoc,
    ← mul_assoc, HahnSeries.single_mul_single, stageLambda_mul]

theorem loopStageMul_eq_zero (n k : ℕ) (p : ℤ) (φ : H) (h : n < k) :
    loopStageMul (Γ := Γ) ω degx pos H n k p φ = 0 := by
  refine TensorProduct.ext' fun f θ => ?_
  rw [loopStageMul_tmul, stageLambda_eq_zero ω degx pos n k h]
  simp












theorem loopStageMul_pow (n j : ℕ) :
    loopStageMul (Γ := Γ) ω degx pos H n 1 0 1 ^ (j + 1) =
      loopStageMul ω degx pos H n (j + 1) 0 1 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, loopStageMul_mul]; simp










variable [LinearOrder J] (degΓ : Γ →+ ℤ)

theorem loopStageMul_smul (n k : ℕ) (p : ℤ) (φ : H) (a : coefficientRing degΓ ω degx pos)
    (t : LoopStage ω degx pos H n) :
    loopStageMul ω degx pos H n k p φ (a • t) = a • loopStageMul ω degx pos H n k p φ t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | tmul f ψ =>
    rw [loopStage_smul_tmul, loopStageMul_tmul, loopStageMul_tmul, loopStage_smul_tmul]
    congr 1
    ext j
    rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_single_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, stageLambda_comm,
      mul_assoc]




end HodgeAtoms.QRR
