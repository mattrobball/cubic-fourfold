module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import Mathlib.Algebra.BigOperators.Finprod

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The sign of a term of the star product `ζ ⋆_τ v` for a family `ζ` of classes with bulk
monomials on the left, of total parity `t`: the sorting sign of the bulk monomials of the blocks
`(ψ, φ, Λ₁)` and, if `t` is odd, the signs of the passage of `ζ` past the bulk monomials of `ψ` and
of the background blocks and past the odd classes of `P₁`. -/
noncomputable def bulkStarFamilySign {L J N : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder N]
    (theta : J → ℤ) (t : ℤ) (deg : N → ℕ) (ψ φ : L × (J →₀ ℕ))
    (Λ₁ : List (L × (J →₀ ℕ))) (P₁ : N →₀ ℕ) : ℂ :=
  let c (m : J →₀ ℕ) : ℤ := if Odd t ∧ Odd (m.sum fun j n => (n : ℤ) * theta j) then -1 else 1
  bulkStarSignIn theta ψ φ Λ₁ * (((c ψ.2 : ℤ) : ℂ) * ((Λ₁.map fun y => ((c y.2 : ℤ) : ℂ)).prod)) *
    (-1 : ℂ) ^ (if Odd t then
      bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ else 0)

/-- For a family of even parity only the sorting sign remains. -/
theorem bulkStarFamilySign_of_even {L J N : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder N]
    (theta : J → ℤ) (t : ℤ) (ht : Even t) (deg : N → ℕ) (ψ φ : L × (J →₀ ℕ))
    (Λ₁ : List (L × (J →₀ ℕ))) (P₁ : N →₀ ℕ) :
    bulkStarFamilySign theta t deg ψ φ Λ₁ P₁ = bulkStarSignIn theta ψ φ Λ₁ := by
  have h : ¬ Odd t := Int.not_odd_iff_even.mpr ht
  simp only [bulkStarFamilySign, h, false_and, ite_false, Int.cast_one, pow_zero, mul_one,
    List.map_const', List.prod_replicate, one_pow]

/-- The star product `ζ ⋆_τ v` at `(l, m)` for an arbitrary family `ζ` of classes, of total parity
`t`, in the place of the bulk derivative of `τ`: the sum over curve classes, a block `ψ` of `v`, a
block `φ` of `ζ`, a list of background blocks of `τ` and a monomial of basis classes of the same
length, a basis class for `ζ` and a loop level of `v`. -/
noncomputable def bulkStarFamily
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
    (l : L) (m : J →₀ ℕ) :
    Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
  ∑ᶠ s : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) ×
        (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N × ℕ,
    if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
        (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
      (character s.1 * bulkStarFamilySign theta t deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
        ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
          fun p => (b.repr (τ p.1.1 p.1.2)) p.2).prod *
        (b.repr (ζ s.2.2.1.1 s.2.2.1.2)) s.2.2.2.2.2.1) •
        Polynomial.monomial s.2.2.2.2.2.2
          (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
            (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
            ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
    else 0

/-- The star product with an arbitrary letter family, written out. -/
theorem bulkStarFamily_def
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
    (l : L) (m : J →₀ ℕ) :
    bulkStarFamily Y theta exponent character b deg B cor τ t ζ v l m =
  ∑ᶠ s : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) ×
        (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N × ℕ,
    if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
        (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
      (character s.1 * bulkStarFamilySign theta t deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
        ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
          fun p => (b.repr (τ p.1.1 p.1.2)) p.2).prod *
        (b.repr (ζ s.2.2.1.1 s.2.2.1.2)) s.2.2.2.2.2.1) •
        Polynomial.monomial s.2.2.2.2.2.2
          (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
            (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
            ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
    else 0 := by rfl

/-- The star product with the bulk derivative of `τ` is the case of the family
`(l, m) ↦ c_a(m) τ(l, m + e_a)`, of the parity of the variable `a`. -/
theorem bulkStarTauV_eq_bulkStarFamily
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
      bulkStarFamily Y theta exponent character b deg B cor τ (theta a)
        (fun l' m' => ((fourierLeftBulkCoefficient theta a m' : ℤ) : ℂ) •
          τ l' (m' + Finsupp.single a 1)) v l m := by
  rw [bulkStarTauV_def, bulkStarFamily_def]
  refine finsum_congr fun s => ?_
  refine if_congr Iff.rfl ?_ rfl
  have hs : bulkStarCoeff theta a deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 =
      bulkStarFamilySign theta (theta a) deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 := by
    rw [bulkStarCoeff_def]
    simp only [bulkStarFamilySign, bulkDerivSign_def]
  rw [hs, map_smul, Finsupp.smul_apply, smul_eq_mul]

end HodgeAtoms
