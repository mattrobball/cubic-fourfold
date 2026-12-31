module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace HodgeAtoms

/-- Differentiating an equivariance `σ(τ_i) = ∑_k M_X i k τ_k` at the origin: if `ρ ∘ σ = ρ` and
the derivatives satisfy the chain rule `∂_α (σ x) = ∑_β M β α • σ (∂_β x)` for the linear
substitution `σ` with matrix `M`, then the Jacobian `J i α = ρ (∂_α τ_i)` intertwines:
`∑_β M β α • J i β = ∑_k M_X i k • J k α`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.jacobian_intertwining"]
theorem jacobian_intertwining {T L J JX : Type*} [Ring T] [Algebra ℂ T] [AddCommGroup L]
    [Module ℂ L] [Fintype J] [Fintype JX]
    (ρ : T →ₗ[ℂ] L) (der : J → T →ₗ[ℂ] T) (σ : T →ₐ[ℂ] T)
    (M : Matrix J J ℂ) (MX : Matrix JX JX ℂ) (τc : JX → T)
    (hρ : ∀ x, ρ (σ x) = ρ x)
    (hchain : ∀ α x, der α (σ x) = ∑ β, M β α • σ (der β x))
    (hτ : ∀ i, σ (τc i) = ∑ k, MX i k • τc k) (i : JX) (α : J) :
    ∑ β, M β α • ρ (der β (τc i)) = ∑ k, MX i k • ρ (der α (τc k)) := by
  have h1 : ρ (der α (σ (τc i))) = ∑ β, M β α • ρ (der β (τc i)) := by
    rw [hchain, map_sum]
    simp only [map_smul, hρ]
  have h2 : ρ (der α (σ (τc i))) = ∑ k, MX i k • ρ (der α (τc k)) := by
    rw [hτ, map_sum, map_sum]
    simp only [map_smul]
  rw [← h1, h2]

end HodgeAtoms
