module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The divisor derivative depends on the weight only through the exponents where the point or
the current coefficient of the family is nonzero. -/
theorem divisorVPrime_congr_weight
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ
      (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (η η' : L →+ ℂ)
    (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial
      (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (l : L) (m : J →₀ ℕ)
    (hτ : ∀ l' m', τ l' m' ≠ 0 → η l' = η' l')
    (hv : v l m ≠ 0 → η l = η' l) :
    divisorVPrime Y theta exponent character b deg B cor η D τ v l m =
      divisorVPrime Y theta exponent character b deg B cor η' D τ v l m := by
  classical
  by_cases hrep : ∃ j, Odd (theta j) ∧ 1 < m j
  · rw [divisorVPrime_of_repeated Y theta exponent character b deg B cor η D τ v l m hrep,
      divisorVPrime_of_repeated Y theta exponent character b deg B cor η' D τ v l m hrep]
  · rw [divisorVPrime_of_not_repeated Y theta exponent character b deg B cor η D τ v l m hrep,
      divisorVPrime_of_not_repeated Y theta exponent character b deg B cor η' D τ v l m hrep]
    have hletter : divisorLetterFamily η D τ = divisorLetterFamily η' D τ := by
      funext l' m'
      rw [divisorLetterFamily_def, divisorLetterFamily_def]
      by_cases ht : τ l' m' = 0
      · rw [ht, smul_zero, smul_zero]
      · rw [hτ l' m' ht]
    have hv' : η l • v l m = η' l • v l m := by
      by_cases hv0 : v l m = 0
      · rw [hv0, smul_zero, smul_zero]
      · rw [hv hv0]
    rw [hletter, hv']

end HodgeAtoms
