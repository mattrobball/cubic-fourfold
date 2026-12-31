module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_monomial
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.LaurentSeries

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

open QRR

/-- The stages `f n` of a series in `H ⊗ ℂ[λ, λ⁻¹]((z))[[Q, x]]` have the coefficients `e d m`
of `Q^d x^m`, each given as a series in `1/λ` whose coefficients are Laurent polynomials in `z`:
the coefficient of `z^k` is the sum over `d`, `m` and `a` of `Q^d x^m λ^a` times the
coefficient of `λ^a z^k` in `e d m`. -/
@[blueprint "has_inverse_lambda_stage_coefficients"]
def HasInverseLambdaStageCoefficients {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (e : Γ → (J →₀ ℕ) → LaurentSeries (LaurentPolynomial H))
    (f : ∀ n, EulerLoopStage ω degx pos H n) : Prop :=
  (∀ n, eulerLoopTransition ω degx pos H n (f (n + 1)) = f n) ∧
    ∀ (n : ℕ) (k : ℤ), eulerLoopCoeff ω degx pos H n k (f n) =
      ∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
        (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
            ((e p.1 p.2).coeff (-a)).coeff k

end HodgeAtoms
