module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.constant_star

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- On a constant column, the bulk and divisor connection inputs are both
constant polynomials in the loop variable. -/
theorem fourierDerivative_constant_input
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
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    let v (l : L) (m : J →₀ ℕ) := if l = 0 ∧ m = 0 then Polynomial.C x else 0
    let constant (P : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :=
      P = Polynomial.C (P.coeff 0)
    (∀ a l m, constant (bulkVPrime Y theta exponent character b deg B cor τ v a l m)) ∧
    (∀ (η : L →+ ℂ) D l m, constant
      (divisorVPrime Y theta exponent character b deg B cor η D τ v l m)) := by
  intro v constant
  have hv : ∀ l m n, n ≠ 0 → (v l m).coeff n = 0 := by
    intro l m n hn
    simp only [v]
    split <;> simp [Polynomial.coeff_C, hn]
  have hstar (t : ℤ) (ζ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (l : L) (m : J →₀ ℕ) :
      constant (bulkStarFamily Y theta exponent character b deg B cor τ t ζ v l m) := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_C]
    split
    · next h => rw [h]
    · next h =>
        exact bulkStarFamily_constant_input Y theta exponent character b deg B cor τ t ζ v hIn hv l m n h
  have hz : constant 0 := by simp [constant]
  constructor
  · intro a l m
    by_cases hr : ∃ j, Odd (theta j) ∧ 1 < m j
    · rw [bulkVPrime_of_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ hr]
      exact hz
    rw [bulkVPrime_of_not_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ hr, bulkStarTauV_eq_bulkStarFamily]
    have hd : bulkDerivV1 theta a v l m = 0 := by
      apply Polynomial.ext
      intro n
      cases n with
      | zero => rw [bulkDerivV1_coeff_zero, Polynomial.coeff_zero]
      | succ n =>
        have hne : m + Finsupp.single a 1 ≠ 0 := by
          intro h
          have he := DFunLike.congr_fun h a
          simp at he
        rw [bulkDerivV1_coeff_succ]
        simp [v, hne]
    rw [hd, zero_add]
    apply hstar
  · intro η D l m
    by_cases hr : ∃ j, Odd (theta j) ∧ 1 < m j
    · rw [divisorVPrime_of_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr]
      exact hz
    rw [divisorVPrime_of_not_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr]
    have hd : η l • v l m = 0 := by
      by_cases hl : l = 0
      · simp [hl]
      · simp [v, hl]
    rw [hd, mul_zero, zero_add]
    apply hstar
end HodgeAtoms
