module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
import all HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- Unfolding equation for the star product family. -/
theorem bulkStarTauV_def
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
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (a : J) (l : L) (m : J →₀ ℕ) :
    bulkStarTauV Y theta exponent character b deg B cor τ v a l m =
      ∑ᶠ s : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) ×
            (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N × ℕ,
        if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
            (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
          (character s.1 * bulkStarCoeff theta a deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
            ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
              fun p => (b.repr (τ p.1.1 p.1.2)) p.2).prod *
            (((fourierLeftBulkCoefficient theta a s.2.2.1.2 : ℤ) : ℂ) *
              (b.repr (τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1))) s.2.2.2.2.2.1)) •
            Polynomial.monomial s.2.2.2.2.2.2
              (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
                (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
                ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
        else 0 := by rfl

/-- The sign of a term of the star product, written out: the sorting sign of all bulk monomials, the
signs of the passage of `∂_a` past the monomials of `ψ` and of the background blocks, and the sign of
its passage past the odd classes of `P₁`. -/
theorem bulkStarCoeff_def {L J N : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder N]
    (theta : J → ℤ) (a : J) (deg : N → ℕ) (ψ φ : L × (J →₀ ℕ))
    (Λ₁ : List (L × (J →₀ ℕ))) (P₁ : N →₀ ℕ) :
    bulkStarCoeff theta a deg ψ φ Λ₁ P₁ =
      bulkStarSignIn theta ψ φ Λ₁ *
        (((bulkDerivSign theta a ψ.2 : ℤ) : ℂ) *
          ((Λ₁.map fun y => ((bulkDerivSign theta a y.2 : ℤ) : ℂ)).prod)) *
        (-1 : ℂ) ^ (if Odd (theta a) then
          bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ else 0) := by rfl

end HodgeAtoms
