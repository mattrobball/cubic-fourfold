module

public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family.reindex

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The star product `(∂_a τ) ⋆_τ v` is carried along an injective additive change `φ` of the
exponents, where the section may in addition be shifted by `s` and scaled by `c`; it vanishes
outside the image of the shifted change. -/
theorem bulkStarTauV_reindex
    (Y : SmoothProjectiveComplexVariety)
    {L L' J : Type} [AddCommGroup L] [AddCommGroup L'] [LinearOrder J]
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
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (a : J) (φ : L →+ L') (hφ : Function.Injective φ) (s : L') (c : ℂ)
    (T : L' → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (V : L' → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hT : FourierCoefficientReindex φ τ T)
    (hV : FourierCoefficientReindex (fun l => φ l + s) (fun l m => c • v l m) V) :
    (∀ l m, bulkStarTauV Y theta (fun d => φ (exponent d)) character b deg B cor T V a (φ l + s) m =
      c • bulkStarTauV Y theta exponent character b deg B cor τ v a l m) ∧
    ∀ l' m, (∀ l, φ l + s ≠ l') →
      bulkStarTauV Y theta (fun d => φ (exponent d)) character b deg B cor T V a l' m = 0 := by
  let ζ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ := fun l m =>
    ((fourierLeftBulkCoefficient theta a m : ℤ) : ℂ) • τ l (m + Finsupp.single a 1)
  let Z : L' → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ := fun l m =>
    ((fourierLeftBulkCoefficient theta a m : ℤ) : ℂ) • T l (m + Finsupp.single a 1)
  have hZv : ∀ l m, Z (φ l) m = ζ l m := fun l m => by
    show ((fourierLeftBulkCoefficient theta a m : ℤ) : ℂ) • T (φ l) (m + Finsupp.single a 1) = _
    rw [fourierCoefficientReindex_apply_of_injective hT hφ]
  have hZ0 : ∀ l' m, Z l' m ≠ 0 → ∃ l, φ l = l' := by
    intro l' m h
    by_contra hne
    exact right_ne_zero_of_smul h
      (fourierCoefficientReindex_eq_zero hT l' _ fun d hd => absurd ⟨d, hd⟩ hne)
  obtain ⟨h1, h2⟩ := bulkStarFamily_reindex Y theta exponent character b deg B cor hIn τ v (theta a) ζ φ
    hφ s c T V hT hV Z hZv hZ0
  exact ⟨fun l m => by rw [bulkStarTauV_eq_bulkStarFamily, bulkStarTauV_eq_bulkStarFamily]; exact h1 l m,
    fun l' m h => by rw [bulkStarTauV_eq_bulkStarFamily]; exact h2 l' m h⟩

/-- The explicit bulk derivative is carried along an injective additive change `φ` of the Novikov
exponents, where the section may in addition be shifted by `s` and scaled by `c`. -/
theorem bulkVPrime_reindex
    (Y : SmoothProjectiveComplexVariety)
    {L L' J : Type} [AddCommGroup L] [AddCommGroup L'] [LinearOrder J]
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
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (a : J) (φ : L →+ L') (hφ : Function.Injective φ) (s : L') (c : ℂ)
    (T : L' → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (V : L' → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hT : FourierCoefficientReindex φ τ T)
    (hV : FourierCoefficientReindex (fun l => φ l + s) (fun l m => c • v l m) V)
    (V' : L' → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hV' : FourierCoefficientReindex (fun l => φ l + s)
      (fun l m => c • bulkVPrime Y theta exponent character b deg B cor τ v a l m) V') :
    V' = bulkVPrime Y theta (fun d => φ (exponent d)) character b deg B cor T V a := by
  have hφs : Function.Injective fun l => φ l + s := fun l l' h => hφ (add_right_cancel h)
  have hVv : ∀ l m, V (φ l + s) m = c • v l m := fourierCoefficientReindex_apply_of_injective hV hφs
  obtain ⟨h1, h2⟩ := bulkStarTauV_reindex Y theta exponent character b deg B cor hIn τ v a φ hφ s c
    T V hT hV
  funext l' m
  by_cases hm : ∃ j, Odd (theta j) ∧ 1 < m j
  · rw [bulkVPrime_of_repeated Y theta _ character b deg B cor T V a l' m hm]
    refine fourierCoefficientReindex_eq_zero hV' l' m fun l _ => ?_
    rw [bulkVPrime_of_repeated Y theta exponent character b deg B cor τ v a l m hm, smul_zero]
  rw [bulkVPrime_of_not_repeated Y theta _ character b deg B cor T V a l' m hm]
  by_cases hl : ∃ l, φ l + s = l'
  · obtain ⟨l, rfl⟩ := hl
    rw [h1 l m, fourierCoefficientReindex_apply_of_injective hV' hφs l m,
      bulkVPrime_of_not_repeated Y theta exponent character b deg B cor τ v a l m hm, smul_add]
    refine congrArg (· + _) (Polynomial.ext fun k => ?_)
    cases k with
    | zero => rw [Polynomial.coeff_smul, bulkDerivV1_coeff_zero, bulkDerivV1_coeff_zero, smul_zero]
    | succ k =>
      rw [Polynomial.coeff_smul, bulkDerivV1_coeff_succ, bulkDerivV1_coeff_succ, hVv,
        Polynomial.coeff_smul, smul_comm]
  · have hne : ∀ l, φ l + s ≠ l' := fun l h => hl ⟨l, h⟩
    have h3 : V l' (m + Finsupp.single a 1) = 0 :=
      fourierCoefficientReindex_eq_zero hV l' _ fun l h => absurd h (hne l)
    rw [h2 l' m hne, fourierCoefficientReindex_eq_zero hV' l' m fun l h => absurd h (hne l), add_zero]
    refine Polynomial.ext fun k => ?_
    cases k with
    | zero => rw [bulkDerivV1_coeff_zero, Polynomial.coeff_zero]
    | succ k => rw [bulkDerivV1_coeff_succ, h3, Polynomial.coeff_zero, Polynomial.coeff_zero, smul_zero]

end HodgeAtoms
