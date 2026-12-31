module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_stage

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

open QRR

variable {Γ J ν M : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
  [AddCommGroup M] [Module (Polynomial ℂ) M]

/-- The element `s · h` of a stage of the `(Q, x)`-completion tensored with a free `ℂ[λ]`-module
`M`, written in the coordinates of a basis `b` of `M`. -/
@[blueprint "stage_basis_coordinates"]
def stageBasisCoordinates (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (n : ℕ) (s : EulerStage ω degx pos n) (h : M) :
    EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) :=
  ∑ j, (s * laurentToEulerStage ω degx pos n (Polynomial.toLaurent (b.repr h j))) ⊗ₜ[ℂ]
    Finsupp.single j 1

/-- The coefficients `a d m k` of `Q^d x^m z^k` are those of the big `J`-function
`J(t) = z + t(z) + ∑ (Q^d / m!) ⟨t(-ψ), …, t(-ψ), b_i / (z - ψ)⟩ b^i` for some input `t` that is
of even total parity, polynomial in `λ` and `z` at every stage, and zero at `Q = x = 0`.
The parity includes the Novikov and parameter monomials and the basis class. Here `b` is a basis over
`ℂ[λ]`, `bd` is the family `b^i`, and `corr` gives the correlators of basis classes. -/
@[blueprint "is_big_j_stage_family"]
def IsBigJStageFamily (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (deg : ν → ℕ) (bd : ν → M) (one : M)
    (corr : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → Polynomial ℂ)
    (a : Γ → (J →₀ ℕ) → ℤ → M) : Prop :=
  ∃ t : ∀ n, EulerLoopStage ω degx pos (ν →₀ ℂ) n,
    (∀ n, eulerLoopTransition ω degx pos (ν →₀ ℂ) n (t (n + 1)) = t n) ∧
    (∀ n, t n ∈ Submodule.span ℂ
      {u | ∃ (d : Γ) (m : J →₀ ℕ) (l k : ℕ) (v : ν →₀ ℂ),
        (∀ i ∈ v.support, Even (degΓ d + m.sum (fun j r => (r : ℤ) * degx j) + (deg i : ℤ))) ∧
        u = (HahnSeries.single (k : ℤ) (eulerStageMonomial ω degx pos n d m *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T (l : ℤ))) :
            LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v}) ∧
    t 0 = 0 ∧
    ∀ (n : ℕ) (k : ℤ),
      ∑ᶠ p : Γ × (J →₀ ℕ), stageBasisCoordinates ω degx pos b n
          (eulerStageMonomial ω degx pos n p.1 p.2) (a p.1 p.2 k) =
        (if k = 1 then stageBasisCoordinates ω degx pos b n 1 one else 0) +
          eulerLoopCoeff ω degx pos (ν →₀ ℂ) n k (t n) +
          if k < 0 then ∑ i, stageBasisCoordinates ω degx pos b n
            (equivariantBigJStageCoefficient degΓ ω degx pos deg corr n (t n) (-k - 1).toNat i)
            (bd i) else 0

end HodgeAtoms
