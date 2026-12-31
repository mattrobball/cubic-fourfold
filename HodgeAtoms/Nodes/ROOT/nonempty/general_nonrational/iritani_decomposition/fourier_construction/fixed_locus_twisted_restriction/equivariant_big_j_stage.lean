module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public noncomputable section

open scoped TensorProduct BigOperators

namespace HodgeAtoms

open QRR

/-- Extend descendant correlators from basis vectors `e_i`, `i ∈ ν`, multilinearly to finite
linear combinations of basis vectors, and read their values in `ℂ[λ, λ⁻¹]`. -/
@[blueprint "basis_correlator_extension"]
def basisCorrelatorExtension {Γ ν : Type} [Fintype ν]
    (corr : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → Polynomial ℂ)
    (m : ℕ) (d : Γ) (a : Fin m → ν →₀ ℂ) (k : Fin m → ℕ) : LaurentPolynomial ℂ :=
  ∑ i : Fin m → ν, (∏ j, a j (i j)) • Polynomial.toLaurent (corr m d i k)

/-- The coefficient of `z^(-k₀-1)` and of the `i`-th dual basis class in the big `J`-function
`z + t(z) + ∑ (Q^d / m!) ⟨t(-ψ), …, t(-ψ), b_i / (z - ψ)⟩_{0,m+1,d} b^i`, at the stage `n` of the
`(Q, x)`-completion. The input `t` has coordinates in the basis `b`, and `corr` gives the
correlators of basis classes with a power of `ψ` at every mark. -/
@[blueprint "equivariant_big_j_stage_coefficient"]
def equivariantBigJStageCoefficient {Γ J ν : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (deg : ν → ℕ)
    (corr : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → Polynomial ℂ)
    (n : ℕ) (t : EulerLoopStage ω degx pos (ν →₀ ℂ) n) (k₀ : ℕ) (i : ν) :
    EulerStage ω degx pos n :=
  eulerStageTwist ω degx pos degΓ (deg i) n
    (∑ᶠ a ∈ {a : Σ m : ℕ, Γ × (Fin m → ℕ) |
        ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)},
      (((a.1.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, a.2.2 j)) •
        Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 a.2.1)) *
        eulerStageCorrelator ω degx pos degΓ (basisCorrelatorExtension corr)
          Finsupp.basisSingleOne deg n a.2.1
          (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
            (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (a.2.2 j : ℤ) t)
            (1 ⊗ₜ[ℂ] Finsupp.single i 1))
          (Fin.snoc (α := fun _ => ℕ) a.2.2 k₀))

end HodgeAtoms
