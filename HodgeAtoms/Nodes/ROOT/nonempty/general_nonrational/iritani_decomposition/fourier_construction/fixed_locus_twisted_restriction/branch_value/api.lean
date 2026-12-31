module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value

public noncomputable section
open scoped TensorProduct BigOperators
namespace HodgeAtoms
open QRR

/-- Unfolding equation for `bigJFixed_branchValue`. -/
theorem bigJFixed_branchValue_def {Γ J ν M H : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    [AddCommGroup M] [Module (Polynomial ℂ) M] [AddCommGroup H] [Module ℂ H]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (deg : ν → ℕ) (bd : ν → M)
    (n : ℕ) (t : EulerLoopStage ω degx pos (ν →₀ ℂ) n)
    (restrict : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → ν) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (x : Σ m : ℕ, Γ × (Fin m → ℕ)) (l : ℤ) :
    bigJFixed_branchValue degΓ ω degx pos b deg bd n t restrict D x l =
      ∑ i, restrict (stageBasisCoordinates ω degx pos b n
        (eulerStageTwist ω degx pos degΓ (deg i) n
          ((((-1 : ℂ) ^ (∑ j, x.2.2 j)) •
              Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                (eulerPolyMonomial Γ degx 0 x.2.1)) *
            ∑ w : Fin x.1 → ν,
              (List.ofFn fun j : Fin x.1 =>
                eulerStageTwist ω degx pos degΓ
                  (∑ r : Fin x.1, if r < j then (deg (w r) : ℤ) else 0) n
                  (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
                    (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (x.2.2 j : ℤ) t) (w j))).prod *
              laurentToEulerStage ω degx pos n
                (D x.1 x.2.1 (Fin.snoc (α := fun _ => ν) w i) x.2.2 l))) (bd i)) := by
  rfl

end HodgeAtoms
