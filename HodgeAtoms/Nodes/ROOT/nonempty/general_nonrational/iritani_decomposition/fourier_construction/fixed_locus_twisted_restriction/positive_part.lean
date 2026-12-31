module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.term_vanish
import HodgeAtoms.Nodes.Concepts.NonnegativeZCoefficientSubring.api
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

/-- The nonnegative part of the twisted J series after subtracting z is its input. -/
theorem eulerJStage_positivePart (ht : t ∈ eulerLoopStagePositive ω' degx pos H n) (k : ℤ) :
    eulerLoopCoeff ω' degx pos H n k t =
      if 0 ≤ k then eulerLoopCoeff ω' degx pos H n k
        (eulerJStage degΓ' ω' degx pos emb corr φ deg dualClass w n t -
          (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω' degx pos n)) ⊗ₜ[ℂ] (1 : H))
      else 0 := by
  classical
  split_ifs with hk
  · by_cases hs : (JIndex Γ I ∩ Function.support
        (fun a => eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass w n t a)).Finite
    · rw [eulerJStage_eq_of_finite_support _ _ _ _ _ _ _ _ _ _ _ _ hs,
        map_sub, map_add, map_add, map_sum]
      have hzero : ∀ a, eulerLoopCoeff ω' degx pos H n k
          (eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass w n t a) = 0 :=
        fun a => eulerLoopCoeff_eulerJTerm_of_ne degΓ' ω' degx pos emb corr φ deg dualClass w n t a k (by omega)
      simp only [hzero, Finset.sum_const_zero, add_zero]
      abel
    · rw [eulerJStage_eq_z_add_t_of_infinite_support _ _ _ _ _ _ _ _ _ _ _ _ hs,
        map_sub, map_add]
      abel
  · rw [eulerLoopStagePositive_def] at ht
    change t ∈ LinearMap.ker (eulerLoopCoeff ω' degx pos H n k)
    refine Submodule.span_le.mpr ?_ ht
    rintro _ ⟨x, f, hf, rfl⟩
    change eulerLoopCoeff ω' degx pos H n k (f ⊗ₜ[ℂ] x) = 0
    rw [eulerLoopCoeff_def, LinearMap.rTensor_tmul]
    change f.coeff k ⊗ₜ[ℂ] x = 0
    rw [Nodes.Concepts.mem_nonnegativeZCoefficientSubring_iff.mp hf k (lt_of_not_ge hk),
      TensorProduct.zero_tmul]

end HodgeAtoms
