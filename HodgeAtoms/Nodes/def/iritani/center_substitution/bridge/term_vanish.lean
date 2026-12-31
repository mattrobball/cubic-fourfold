module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public section

open scoped TensorProduct

namespace HodgeAtoms

open QRR

variable {Γ Γ' J H I : Type} [AddCommMonoid Γ] [AddCommMonoid Γ'] [LinearOrder J] [Ring H]
    [Algebra ℂ H] [Fintype I] (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (emb : Γ →+ Γ') (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H)
    (w : Γ → LaurentPolynomial ℂ) (n : ℕ) (t : EulerLoopStage ω' degx pos H n)

/-- A term of the twisted J-function is zero if its correlators are zero. -/
theorem eulerJTerm_eq_zero_of_corr (q : ℕ) (d : Γ) (k : Fin q → ℕ) (i : I) (k₀ : ℕ)
    (h : ∀ x, corr (q + 1) d x (Fin.snoc (α := fun _ => ℕ) k k₀) = 0) :
    eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass w n t ⟨q, d, k, i, k₀⟩ = 0 := by
  have hz : ∀ x : Fin (q + 1) → I, corr (q + 1) d (fun j => φ (x j))
      (Fin.snoc (α := fun _ => ℕ) k k₀) = 0 := fun x => h _
  rw [eulerJTerm_def]
  dsimp only
  rw [eulerStageCorrelator_def]
  simp only [hz, map_zero, mul_zero, Finset.sum_const_zero]
  generalize dualClass i = X
  induction X using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul v x =>
    rw [insertLaurentClass_tmul, mul_zero, HahnSeries.single_eq_zero, TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- A term of the twisted J-function with output cotangent power `k₀` has only the power
`-k₀-1` of `z`. -/
theorem eulerLoopCoeff_eulerJTerm_of_ne (j : Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ) (p : ℤ)
    (hp : p ≠ -(j.2.2.2.2 : ℤ) - 1) :
    eulerLoopCoeff ω' degx pos H n p
      (eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass w n t j) = 0 := by
  rw [eulerJTerm_def]
  dsimp only
  generalize eulerStageTwist ω' degx pos degΓ' _ n _ = g
  generalize dualClass j.2.2.2.1 = X
  induction X using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul v x =>
    rw [insertLaurentClass_tmul, eulerLoopCoeff_def, LinearMap.rTensor_tmul]
    change (HahnSeries.single (-(j.2.2.2.2 : ℤ) - 1) _).coeff p ⊗ₜ[ℂ] x = 0
    rw [HahnSeries.coeff_single_of_ne hp, TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end HodgeAtoms
