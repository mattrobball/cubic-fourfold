module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_expansion_at_zero
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_expansion_at_zero

public section

open scoped TensorProduct

namespace HodgeAtoms

open QRR

/-- The stages have the prescribed coefficients if they are compatible and each coefficient of a
power of `z` is the sum of the monomials times the prescribed coefficients. -/
theorem hasInverseLambdaStageCoefficients_iff {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (e : Γ → (J →₀ ℕ) → LaurentSeries (LaurentPolynomial H))
    (f : ∀ n, EulerLoopStage ω degx pos H n) :
    HasInverseLambdaStageCoefficients ω degx pos e f ↔
      (∀ n, eulerLoopTransition ω degx pos H n (f (n + 1)) = f n) ∧
        ∀ (n : ℕ) (k : ℤ), eulerLoopCoeff ω degx pos H n k (f n) =
          ∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
            (eulerStageMonomial ω degx pos n p.1 p.2 *
              laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
                ((e p.1 p.2).coeff (-a)).coeff k :=
  Iff.rfl

end HodgeAtoms
