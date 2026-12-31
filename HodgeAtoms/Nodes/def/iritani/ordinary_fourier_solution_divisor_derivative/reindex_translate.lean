module

public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.reindex

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The divisor derivative after a change of the Novikov exponents: if `v'` is the divisor derivative of
`v`, then the reindexed family of `v'` is the divisor derivative of the reindexed family of `v`. -/
theorem eq_divisorVPrime_of_reindex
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
    (v v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v l m = 0)
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (φ : L →+ L') (hφ : Function.Injective φ) (η' : L' →+ ℂ) (hη : ∀ l, η' (φ l) = η l)
    (T : L' → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (V V' : L' → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hT : FourierCoefficientReindex φ τ T)
    (hv' : v' = divisorVPrime Y theta exponent character b deg B cor η D τ v)
    (hV : FourierCoefficientReindex φ v V) (hV' : FourierCoefficientReindex φ v' V') :
    V' = divisorVPrime Y theta (fun d => φ (exponent d)) character b deg B cor η' D T V := by
  subst hv'
  have h0 : ∀ {u : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
      {U : L' → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)},
      FourierCoefficientReindex φ u U →
        FourierCoefficientReindex (fun l => φ l + 0) (fun l m => (1 : ℂ) • u l m) U := by
    intro u U h
    simp only [add_zero, one_smul]
    exact h
  funext l' m
  have h := divisorVPrime_reindex Y theta exponent character b deg B cor hIn τ v hodd η D φ hφ 0 1 η' hη
    T V hT (h0 hV) V' (h0 hV') l' m
  rwa [map_zero, zero_smul, add_zero] at h

/-- The divisor derivative after a change of the Novikov exponents, with a shift by `s` and a scalar `κ`:
if `v'` is the divisor derivative of `v` plus `η' s` times `z v` minus a multiple of the translate of `v`
by `u`, then the reindexed family of `v'` is the divisor derivative of the reindexed family of `v` minus
the same multiple of its translate by `φ u`. The weight of the shift `s` absorbs the first correction. -/
theorem divisorVPrime_reindex_translate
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
    (v v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v l m = 0)
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (φ : L →+ L') (hφ : Function.Injective φ) (η' : L' →+ ℂ) (hη : ∀ l, η' (φ l) = η l)
    (T : L' → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (V V' : L' → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hT : FourierCoefficientReindex φ τ T)
    (s : L') (κ c₁ : ℂ) (u : L)
    (hv' : ∀ l m, v' l m = divisorVPrime Y theta exponent character b deg B cor η D τ v l m +
      η' s • (Polynomial.X * v l m) - c₁ • v (l + u) m)
    (hV : FourierCoefficientReindex (fun l => φ l + s) (fun l m => κ • v l m) V)
    (hV' : FourierCoefficientReindex (fun l => φ l + s) (fun l m => κ • v' l m) V')
    (l' : L') (m : J →₀ ℕ) :
    V' l' m = divisorVPrime Y theta (fun d => φ (exponent d)) character b deg B cor η' D T V l' m -
      c₁ • V (l' + φ u) m := by
  have hφs : Function.Injective fun l => φ l + s := fun l l' h => hφ (add_right_cancel h)
  obtain ⟨W, hW⟩ := fourierCoefficientReindex_exists_of_fibre_finite (exponent := fun l : L => φ l + s)
    (v := fun l m => κ • divisorVPrime Y theta exponent character b deg B cor η D τ v l m)
    fun l' m => (Set.finite_singleton l').preimage hφs.injOn |>.subset fun d hd => hd.1
  have h := divisorVPrime_reindex Y theta exponent character b deg B cor hIn τ v hodd η D φ hφ s κ η' hη
    T V hT hV W hW l' m
  rw [← h]
  have hVv := fourierCoefficientReindex_apply_of_injective hV hφs
  by_cases hl : ∃ l, φ l + s = l'
  · obtain ⟨l, rfl⟩ := hl
    have h1 : φ l + s + φ u = φ (l + u) + s := by rw [map_add]; abel
    rw [h1, hVv, hVv, fourierCoefficientReindex_apply_of_injective hW hφs,
      fourierCoefficientReindex_apply_of_injective hV' hφs, hv', smul_sub, smul_add]
    have h2 : κ • (η' s • (Polynomial.X * v l m)) = η' s • (Polynomial.X * κ • v l m) := by
      refine Polynomial.ext fun k => ?_
      cases k with
      | zero => simp only [Polynomial.coeff_smul, Polynomial.coeff_X_mul_zero, smul_zero]
      | succ k =>
        simp only [Polynomial.coeff_smul, Polynomial.coeff_X_mul]
        rw [smul_comm κ (η' s)]
    rw [h2, smul_comm κ c₁]
  · have hne : ∀ l, φ l + s ≠ l' := fun l h => hl ⟨l, h⟩
    have hne' : ∀ l, φ l + s ≠ l' + φ u := fun l h => hne (l - u) (by
      rw [map_sub, sub_add_eq_add_sub, h, add_sub_cancel_right])
    rw [fourierCoefficientReindex_eq_zero hV' l' m fun l h => absurd h (hne l),
      fourierCoefficientReindex_eq_zero hW l' m fun l h => absurd h (hne l),
      fourierCoefficientReindex_eq_zero hV l' m fun l h => absurd h (hne l),
      fourierCoefficientReindex_eq_zero hV (l' + φ u) m fun l h => absurd h (hne' l),
      mul_zero, smul_zero, smul_zero, add_zero, sub_zero]

end HodgeAtoms
