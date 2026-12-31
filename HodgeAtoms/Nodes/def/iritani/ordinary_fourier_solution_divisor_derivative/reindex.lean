module

public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family.reindex

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The divisor derivative of a family is carried along an injective additive change `φ` of the
Novikov exponents, where the section may in addition be shifted by `s` and scaled by `c`. The weight of
the shift adds the multiple `η' s` of `z V`. -/
theorem divisorVPrime_reindex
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
    (hodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v l m = 0)
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (φ : L →+ L') (hφ : Function.Injective φ) (s : L') (c : ℂ)
    (η' : L' →+ ℂ) (hη : ∀ l, η' (φ l) = η l)
    (T : L' → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (V : L' → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hT : FourierCoefficientReindex φ τ T)
    (hV : FourierCoefficientReindex (fun l => φ l + s) (fun l m => c • v l m) V)
    (V' : L' → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hV' : FourierCoefficientReindex (fun l => φ l + s)
      (fun l m => c • divisorVPrime Y theta exponent character b deg B cor η D τ v l m) V')
    (l' : L') (m : J →₀ ℕ) :
    V' l' m + η' s • (Polynomial.X * V l' m) =
      divisorVPrime Y theta (fun d => φ (exponent d)) character b deg B cor η' D T V l' m := by
  have hφs : Function.Injective fun l => φ l + s := fun l l' h => hφ (add_right_cancel h)
  have hTv : ∀ l m, T (φ l) m = τ l m := fourierCoefficientReindex_apply_of_injective hT hφ
  have hVv : ∀ l m, V (φ l + s) m = c • v l m := fourierCoefficientReindex_apply_of_injective hV hφs
  have hZv : ∀ l m, divisorLetterFamily η' D T (φ l) m = divisorLetterFamily η D τ l m := fun l m => by
    rw [divisorLetterFamily_def, divisorLetterFamily_def, hη, hTv]
    refine congrArg (fun z => η l • τ l m + z) ?_
    by_cases h0 : (l, m) = 0
    · have h1 : (φ l, m) = 0 := Prod.ext
        ((congrArg φ (congrArg (fun q : L × (J →₀ ℕ) => q.1) h0)).trans (map_zero φ))
        (congrArg (fun q : L × (J →₀ ℕ) => q.2) h0)
      rw [if_pos h0, if_pos h1]
    · have h1 : (φ l, m) ≠ 0 := fun h => h0 <| Prod.ext
        (hφ ((congrArg (fun q : L' × (J →₀ ℕ) => q.1) h).trans (map_zero φ).symm))
        (congrArg (fun q : L' × (J →₀ ℕ) => q.2) h)
      rw [if_neg h0, if_neg h1]
  have hZ0 : ∀ l' m, divisorLetterFamily η' D T l' m ≠ 0 → ∃ l, φ l = l' := by
    intro l' m h
    by_contra hne
    refine h ?_
    rw [divisorLetterFamily_def, fourierCoefficientReindex_eq_zero hT l' m fun d hd =>
      absurd ⟨d, hd⟩ hne, smul_zero, zero_add]
    exact if_neg fun h0 => hne ⟨0, (map_zero φ).trans
      (congrArg (fun q : L' × (J →₀ ℕ) => q.1) h0).symm⟩
  obtain ⟨h1, h2⟩ := bulkStarFamily_reindex Y theta exponent character b deg B cor hIn τ v 0
    (divisorLetterFamily η D τ) φ hφ s c T V hT hV (divisorLetterFamily η' D T) hZv hZ0
  by_cases hm : ∃ j, Odd (theta j) ∧ 1 < m j
  · rw [divisorVPrime_of_repeated Y theta _ character b deg B cor η' D T V l' m hm,
      fourierCoefficientReindex_eq_zero hV' l' m fun l _ => by
        rw [divisorVPrime_of_repeated Y theta exponent character b deg B cor η D τ v l m hm, smul_zero],
      fourierCoefficientReindex_eq_zero hV l' m fun l _ => by rw [hodd l m hm, smul_zero],
      mul_zero, smul_zero, add_zero]
  rw [divisorVPrime_of_not_repeated Y theta _ character b deg B cor η' D T V l' m hm]
  by_cases hl : ∃ l, φ l + s = l'
  · obtain ⟨l, rfl⟩ := hl
    rw [h1 l m, fourierCoefficientReindex_apply_of_injective hV' hφs l m,
      divisorVPrime_of_not_repeated Y theta exponent character b deg B cor η D τ v l m hm, smul_add,
      hVv, map_add, hη, add_right_comm]
    refine congrArg (· + _) (Polynomial.ext fun k => ?_)
    cases k with
    | zero => simp only [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_X_mul_zero,
        smul_zero, add_zero]
    | succ k =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_X_mul, add_smul]
      rw [smul_comm c (η l)]
  · have hne : ∀ l, φ l + s ≠ l' := fun l h => hl ⟨l, h⟩
    rw [h2 l' m hne, fourierCoefficientReindex_eq_zero hV' l' m fun l h => absurd h (hne l),
      fourierCoefficientReindex_eq_zero hV l' m fun l h => absurd h (hne l), smul_zero, mul_zero,
      smul_zero]

end HodgeAtoms
