module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The derivative of the bulk point `τ` in the direction of a divisor class `D`: the weight `η` of
the Novikov exponent acts on `τ`, and `D` is added at the unit exponent. -/
def divisorLetterFamily {Y : SmoothProjectiveComplexVariety}
    {L J : Type} [AddCommGroup L]
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l : L) (m : J →₀ ℕ) :
    OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
  η l • τ l m + if (l, m) = 0 then D else 0

theorem divisorLetterFamily_def {Y : SmoothProjectiveComplexVariety}
    {L J : Type} [AddCommGroup L]
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l : L) (m : J →₀ ℕ) :
    divisorLetterFamily η D τ l m = η l • τ l m + if (l, m) = 0 then D else 0 := by rfl

/-- The derivative of a family `v` in the direction of a divisor class `D`, for the quantum connection
at the bulk point `τ`: `z η v + (η τ + D) ⋆_τ v`, and zero at the monomials that repeat an odd bulk
variable. -/
def divisorVPrime
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (l : L) (m : J →₀ ℕ) :
    Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
  if ∃ j, Odd (theta j) ∧ 1 < m j then 0
  else Polynomial.X * (η l • v l m) + bulkStarFamily Y theta exponent character b deg B cor τ 0
    (divisorLetterFamily η D τ) v l m

theorem divisorVPrime_of_not_repeated
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (l : L) (m : J →₀ ℕ) (h : ¬ ∃ j, Odd (theta j) ∧ 1 < m j) :
    divisorVPrime Y theta exponent character b deg B cor η D τ v l m =
      Polynomial.X * (η l • v l m) + bulkStarFamily Y theta exponent character b deg B cor τ 0
        (divisorLetterFamily η D τ) v l m := by
  simp [divisorVPrime, h]

theorem divisorVPrime_of_repeated
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (l : L) (m : J →₀ ℕ) (h : ∃ j, Odd (theta j) ∧ 1 < m j) :
    divisorVPrime Y theta exponent character b deg B cor η D τ v l m = 0 := by
  simp [divisorVPrime, h]

end HodgeAtoms
