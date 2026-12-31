module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import Mathlib.Algebra.BigOperators.Finprod

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- A primary input with no positive loop powers stays constant in the loop
variable under the quantum product with a letter family. -/
theorem bulkStarFamily_constant_input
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
    (t : ℤ) (ζ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (hv : ∀ l m n, n ≠ 0 → (v l m).coeff n = 0)
    (l : L) (m : J →₀ ℕ) (n : ℕ) (hn : n ≠ 0) :
    (bulkStarFamily Y theta exponent character b deg B cor τ t ζ v l m).coeff n = 0 := by
  rw [bulkStarFamily_def]
  refine finsum_induction (fun P : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) => P.coeff n = 0) (Polynomial.coeff_zero _) ?_ ?_
  · intro P Q hp hq
    rw [Polynomial.coeff_add, hp, hq, zero_add]
  · rintro ⟨d, ψ, φ, blocks, P, i, k⟩
    dsimp only
    split
    · rw [Polynomial.coeff_smul, Polynomial.coeff_monomial, Finsupp.single_apply]
      split
      · next hk =>
          subst k
          rw [hv _ _ n hn, bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn, smul_zero]
      · exact smul_zero _
    · exact Polynomial.coeff_zero _
end HodgeAtoms
