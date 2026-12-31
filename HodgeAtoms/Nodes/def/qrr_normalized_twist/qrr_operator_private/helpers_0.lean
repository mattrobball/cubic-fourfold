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



theorem polyMonomial_comm (k : ℕ) (d : Γ) (x : Poly Γ degx) :
    polyMonomial Γ degx k d * x = x * polyMonomial Γ degx k d := by
  have key : ∀ (a : AddMonoidAlgebra ℂ (ℕ × Γ)) (b : BulkSuperPolynomialAlgebra ℂ degx),
      polyMonomial Γ degx k d * (show Poly Γ degx from a ⊗ₜ[ℂ] b) =
        (show Poly Γ degx from a ⊗ₜ[ℂ] b) * polyMonomial Γ degx k d := by
    intro a b
    have h : (AddMonoidAlgebra.single (k, d) (1 : ℂ) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx) :
        AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) * a ⊗ₜ[ℂ] b =
      (a ⊗ₜ[ℂ] b : AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) *
        (AddMonoidAlgebra.single (k, d) (1 : ℂ) ⊗ₜ[ℂ] 1) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm _ a,
        one_mul, mul_one]
    exact h
  have hspan : x ∈ AddSubmonoid.closure {y : Poly Γ degx | ∃ a b, y =
      (show Poly Γ degx from (a : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
        (b : BulkSuperPolynomialAlgebra ℂ degx))} := by
    refine TensorProduct.inductionOn (R := ℂ) (M := AddMonoidAlgebra ℂ (ℕ × Γ))
      (N := BulkSuperPolynomialAlgebra ℂ degx)
      (motive := fun x => (show Poly Γ degx from x) ∈ AddSubmonoid.closure
        {y : Poly Γ degx | ∃ a b, y = (show Poly Γ degx from (a : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ]
          (b : BulkSuperPolynomialAlgebra ℂ degx))}) x ?_ ?_
    · exact fun a b => AddSubmonoid.subset_closure ⟨a, b, rfl⟩
    · exact fun a b ha hb => add_mem ha hb
  induction hspan using AddSubmonoid.closure_induction with
  | mem y hy => obtain ⟨a, b, rfl⟩ := hy; exact key a b
  | zero => rw [mul_zero, zero_mul]
  | add a b _ _ ha hb => rw [mul_add, add_mul, ha, hb]





















theorem exp_eq_complex_sum {A : Type} [Ring A] [Algebra ℂ A] {a : A} {k : ℕ} (h : a ^ k = 0) :
    letI : Module ℚ A := Module.compHom _ (algebraMap ℚ ℂ)
    IsNilpotent.exp a = ∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹) • a ^ j := by
  let _ : Module ℚ A := Module.compHom _ (algebraMap ℚ ℂ)
  refine (IsNilpotent.exp_eq_sum h).trans (Finset.sum_congr rfl fun j _ => ?_)
  change (algebraMap ℚ ℂ ((j.factorial : ℚ)⁻¹)) • (a ^ j) = _
  rw [map_inv₀, map_natCast]

theorem lmul_exp_eq_sum (n : ℕ) (x : LoopStage (Γ := Γ) ω degx pos H n) {k : ℕ} (h : x ^ k = 0) :
    letI : Module ℚ (LoopStage (Γ := Γ) ω degx pos H n) := Module.compHom _ (algebraMap ℚ ℂ)
    (Algebra.lmul ℂ (LoopStage ω degx pos H n) (IsNilpotent.exp x) :
      Module.End ℂ (LoopStage ω degx pos H n)) = ∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹) •
        (Algebra.lmul ℂ (LoopStage ω degx pos H n) x : Module.End ℂ (LoopStage ω degx pos H n)) ^ j := by
  have h1 := exp_eq_complex_sum (A := LoopStage (Γ := Γ) ω degx pos H n) (a := x) (k := k) h
  refine (congrArg (Algebra.lmul ℂ (LoopStage ω degx pos H n)) h1).trans ?_
  simp only [map_sum, map_smul, map_pow]











end HodgeAtoms.QRR
