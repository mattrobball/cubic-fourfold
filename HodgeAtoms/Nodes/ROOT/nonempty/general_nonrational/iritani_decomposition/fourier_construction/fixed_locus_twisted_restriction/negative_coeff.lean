module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_part
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public section

open scoped TensorProduct Classical

namespace HodgeAtoms

open QRR

variable {Γ Γ' J H I : Type} [AddCommMonoid Γ] [AddCommMonoid Γ'] [LinearOrder J] [Ring H]
    [Algebra ℂ H] [Fintype I] (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (emb : Γ →+ Γ') (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H)
    (w : Γ → LaurentPolynomial ℂ) (n : ℕ) (t : EulerLoopStage ω' degx pos H n)

/-- At negative powers of `z`, the twisted J-stage coefficient is the finite sum of the
individual J-term coefficients when the term family has finite support, and zero otherwise. -/
theorem eulerJStage_negative_coeff
    (ht : t ∈ eulerLoopStagePositive ω' degx pos H n) (k : ℤ) (hk : k < 0) :
    eulerLoopCoeff ω' degx pos H n k
      (eulerJStage degΓ' ω' degx pos emb corr φ deg dualClass w n t) =
      if hs : (JIndex Γ I ∩ Function.support
          (fun a => eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass w n t a)).Finite then
        ∑ a ∈ hs.toFinset,
          eulerLoopCoeff ω' degx pos H n k
            (eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass w n t a)
      else 0 := by
  classical
  have hz : eulerLoopCoeff ω' degx pos H n k
      ((HahnSeries.single 1 1 : LaurentSeries (EulerStage ω' degx pos n)) ⊗ₜ[ℂ] (1 : H)) = 0 := by
    rw [eulerLoopCoeff_def, LinearMap.rTensor_tmul]
    change ((HahnSeries.single (1 : ℤ) (1 : EulerStage ω' degx pos n) :
      LaurentSeries (EulerStage ω' degx pos n)).coeff k) ⊗ₜ[ℂ] (1 : H) = 0
    rw [HahnSeries.coeff_single_of_ne (show k ≠ 1 by omega), TensorProduct.zero_tmul]
  have ht0 : eulerLoopCoeff ω' degx pos H n k t = 0 := by
    simpa [not_le.mpr hk] using
      (eulerJStage_positivePart degΓ' ω' degx pos emb corr φ deg dualClass w n t ht k)
  split_ifs with hs
  · rw [eulerJStage_eq_of_finite_support _ _ _ _ _ _ _ _ _ _ _ _ hs,
      map_add, map_add, map_sum]
    simp only [hz, ht0, zero_add]
  · rw [eulerJStage_eq_z_add_t_of_infinite_support _ _ _ _ _ _ _ _ _ _ _ _ hs,
      map_add, hz, ht0, zero_add]

end HodgeAtoms
