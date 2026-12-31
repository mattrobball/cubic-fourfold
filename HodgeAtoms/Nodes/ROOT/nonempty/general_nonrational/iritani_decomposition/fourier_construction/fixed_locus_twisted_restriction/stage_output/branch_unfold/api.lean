module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public noncomputable section
open scoped TensorProduct BigOperators
namespace HodgeAtoms
open QRR

/-- Unfolding equation for `bigJFixed_stageOutput`. -/
theorem bigJFixed_stageOutput_def {Γ J ν M H : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    [AddCommGroup M] [Module (Polynomial ℂ) M] [AddCommGroup H] [Module ℂ H]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (deg : ν → ℕ) (bd : ν → M)
    (n : ℕ) (t : EulerLoopStage ω degx pos (ν →₀ ℂ) n)
    (restrict : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H)
    (corr : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → LaurentPolynomial ℂ) (k₀ : ℕ) :
    bigJFixed_stageOutput degΓ ω degx pos b deg bd n t restrict corr k₀ =
      ∑ i, restrict (stageBasisCoordinates ω degx pos b n
        (eulerStageTwist ω degx pos degΓ (deg i) n
          (∑ᶠ a ∈ {a : Σ m : ℕ, Γ × (Fin m → ℕ) |
              ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)},
            (((a.1.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, a.2.2 j)) •
              Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                (eulerPolyMonomial Γ degx 0 a.2.1)) *
              eulerStageCorrelator ω degx pos degΓ
                (fun m d (a : Fin m → ν →₀ ℂ) k =>
                  ∑ i : Fin m → ν, (∏ j, a j (i j)) • corr m d i k)
                Finsupp.basisSingleOne deg n a.2.1
                (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
                  (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (a.2.2 j : ℤ) t)
                  (1 ⊗ₜ[ℂ] Finsupp.single i 1))
                (Fin.snoc (α := fun _ => ℕ) a.2.2 k₀))) (bd i)) := by
  rfl

end HodgeAtoms
