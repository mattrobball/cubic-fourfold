module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyMonomial
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR



/-- The generators of the ideal `I_N`: `λ⁻ᴺ`, the `Q^d` of energy at least `N`, the monomials of
total order at least `N` in the variables among the first `N`, and the remaining variables. The
variable `x_j` is the one with number `pos j + 1`. -/
def filtrationGenerators {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (N : ℕ) : Set (Poly Γ degx) :=
  {p | p = polyMonomial Γ degx N 0 ∨
    (∃ d : Γ, (N : ℝ) ≤ ω d ∧ p = polyMonomial Γ degx 0 d) ∨
    (∃ ℓ : List J, N ≤ ℓ.length ∧ (∀ j ∈ ℓ, pos j < N) ∧ p = (ℓ.map (polyVar Γ degx)).prod) ∨
    ∃ j : J, N ≤ pos j ∧ p = polyVar Γ degx j}















end HodgeAtoms.QRR
