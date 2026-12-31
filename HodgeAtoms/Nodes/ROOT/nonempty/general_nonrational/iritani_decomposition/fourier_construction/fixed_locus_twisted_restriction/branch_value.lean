module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moment_word
import TauCeti.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public noncomputable section
open scoped TensorProduct BigOperators
namespace HodgeAtoms
open QRR

/-- The restricted contribution of a single moving branch of specified arity, degree and input powers, before division by its mark factorial. -/
def bigJFixed_branchValue {Γ J ν M H : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    [AddCommGroup M] [Module (Polynomial ℂ) M] [AddCommGroup H] [Module ℂ H]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (deg : ν → ℕ) (bd : ν → M)
    (n : ℕ) (t : EulerLoopStage ω degx pos (ν →₀ ℂ) n)
    (restrict : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → ν) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (x : Σ m : ℕ, Γ × (Fin m → ℕ)) (l : ℤ) : EulerStage ω degx pos n ⊗[ℂ] H :=
  let a := laurentToEulerStage ω degx pos n
  let φ : Module.Basis ν ℂ (ν →₀ ℂ) := Finsupp.basisSingleOne
  let scale := ((-1 : ℂ) ^ (∑ j, x.2.2 j)) •
    Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 x.2.1)
  let factors := fun w : Fin x.1 → ν =>
    (List.ofFn fun j : Fin x.1 =>
      eulerStageTwist ω degx pos degΓ
        (∑ r : Fin x.1, if r < j then (deg (w r) : ℤ) else 0) n
        ((φ.baseChange (EulerStage ω degx pos n)).repr
          (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (x.2.2 j : ℤ) t) (w j))).prod
  ∑ i, restrict (stageBasisCoordinates ω degx pos b n
    (eulerStageTwist ω degx pos degΓ (deg i) n
      (scale * ∑ w, factors w * a (D x.1 x.2.1 (Fin.snoc (α := fun _ => ν) w i) x.2.2 l))) (bd i))

end HodgeAtoms
