module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import Mathlib.Algebra.BigOperators.Finprod

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The first summand of `v'`: `z ∂_a v`, as a polynomial family. -/
noncomputable def bulkDerivV1 {L J H : Type*} [AddCommGroup L] [LinearOrder J]
    [Ring H] [Module ℂ H] (theta : J → ℤ) (a : J)
    (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (m : J →₀ ℕ) : Polynomial H :=
  ((fourierLeftBulkCoefficient theta a m : ℤ) : ℂ) • (Polynomial.X * v l (m + Finsupp.single a 1))

/-- The loop coefficients of `z ∂_a v` shifted by one are those of `∂_a v`. -/
theorem bulkDerivV1_coeff_succ {L J H : Type*} [AddCommGroup L] [LinearOrder J]
    [Ring H] [Module ℂ H] (theta : J → ℤ) (a : J)
    (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (m : J →₀ ℕ) (k : ℕ) :
    (bulkDerivV1 theta a v l m).coeff (k + 1) =
      ((fourierLeftBulkCoefficient theta a m : ℤ) : ℂ) • ((v l (m + Finsupp.single a 1)).coeff k) := by
  simp [bulkDerivV1, Polynomial.coeff_X_mul]

/-- The constant loop coefficient of `z ∂_a v` vanishes. -/
theorem bulkDerivV1_coeff_zero {L J H : Type*} [AddCommGroup L] [LinearOrder J]
    [Ring H] [Module ℂ H] (theta : J → ℤ) (a : J)
    (v : L → (J →₀ ℕ) → Polynomial H) (l : L) (m : J →₀ ℕ) :
    (bulkDerivV1 theta a v l m).coeff 0 = 0 := by
  simp [bulkDerivV1]

/-- The Koszul sign of the inner block list `(ψ, φ, Λ₁)` in the star product. -/
noncomputable def bulkStarSignIn {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (ψ φ : L × (J →₀ ℕ)) (Λ₁ : List (L × (J →₀ ℕ))) : ℂ :=
  ((bulkKoszulSign theta (((ψ :: φ :: Λ₁).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) :
    ℤ) : ℂ)

/-- The derivative sign twist of the inner blocks `(ψ, Λ₁)` in the star product. -/
noncomputable def bulkStarTwist {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (a : J) (ψ : L × (J →₀ ℕ)) (Λ₁ : List (L × (J →₀ ℕ))) : ℂ :=
  ((bulkDerivSign theta a ψ.2 : ℤ) : ℂ) *
    ((Λ₁.map fun y => ((bulkDerivSign theta a y.2 : ℤ) : ℂ)).prod)

/-- The odd-label factor of the primary monomial `P₁` in the star product. -/
noncomputable def bulkStarOddFactor {J N : Type*} [LinearOrder N] (theta : J → ℤ) (a : J)
    (deg : N → ℕ) (P₁ : N →₀ ℕ) : ℂ :=
  (-1 : ℂ) ^ (if Odd (theta a) then
    bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ else 0)

/-- The full inner sign coefficient of the star product. -/
noncomputable def bulkStarCoeff {L J N : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder N]
    (theta : J → ℤ) (a : J) (deg : N → ℕ) (ψ φ : L × (J →₀ ℕ))
    (Λ₁ : List (L × (J →₀ ℕ))) (P₁ : N →₀ ℕ) : ℂ :=
  bulkStarSignIn theta ψ φ Λ₁ * bulkStarTwist theta a ψ Λ₁ * bulkStarOddFactor theta a deg P₁

/-- The second summand of `v'`: `(∂_a τ) ⋆_τ v`, as a polynomial family. The
sum is over curve classes `dd₁` for the quantum product, a `v`-block `ψ`, a
`τ`-derivative block `φ`, a list `Λ₁` of background `τ`-blocks, a primary
monomial `P₁` whose sorted word has the length of `Λ₁`, a primary direction
`i` and a loop level `k` from `v`. -/
noncomputable def bulkStarTauV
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
    Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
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
    else 0

/-- The full output family `v'`: `z ∂_a v + (∂_a τ) ⋆_τ v`, set to zero at
monomials repeating an odd bulk variable. -/
noncomputable def bulkVPrime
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
    Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
  if ∃ j, Odd (theta j) ∧ 1 < m j then 0
  else bulkDerivV1 theta a v l m +
    bulkStarTauV Y theta exponent character b deg B cor τ v a l m

/-- `v'` at a non-repeating monomial is the sum of its two summands. -/
theorem bulkVPrime_of_not_repeated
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
    (a : J) (l : L) (m : J →₀ ℕ) (h : ¬ ∃ j, Odd (theta j) ∧ 1 < m j) :
    bulkVPrime Y theta exponent character b deg B cor τ v a l m =
      bulkDerivV1 theta a v l m + bulkStarTauV Y theta exponent character b deg B cor τ v a l m := by
  simp [bulkVPrime, h]

/-- `v'` at a repeating monomial vanishes. -/
theorem bulkVPrime_of_repeated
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
    (a : J) (l : L) (m : J →₀ ℕ) (h : ∃ j, Odd (theta j) ∧ 1 < m j) :
    bulkVPrime Y theta exponent character b deg B cor τ v a l m = 0 := by
  simp [bulkVPrime, h]

end HodgeAtoms
