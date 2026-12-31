module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.unique
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_family
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_star
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The left bulk derivative of a Fourier solution value, shifted by one loop mode, is the solution
value of the explicit family `z ∂_a v + (∂_a τ) ⋆_τ v`. -/
theorem ordinaryFourierSolutionValue_bulkVPrime
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hτ00 : τ 0 0 = 0)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (hout : OrdinaryFourierSolutionValue Y theta exponent character τ v out)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (a : J) :
    OrdinaryFourierSolutionValue Y theta exponent character τ
      (bulkVPrime Y theta exponent character b deg B cor τ v a)
      (fun l m z => fourierLeftBulkCoefficient theta a m •
        out l (m + Finsupp.single a 1) (z - 1)) := by
  have hraw := hout
  rw [ordinaryFourierSolutionValue_def_rawTerm] at hraw
  obtain ⟨B', cor', hIn', hAll⟩ := hraw
  obtain ⟨rfl, rfl⟩ := ordinaryFundamentalSolutionInputs_unique Y B' B cor' cor hIn' hIn
  exact ordinaryFourierSolutionValue_of_valueFamily Y theta exponent character A τ v out hcharAdd
    hexpAdd hexpFibFinite hexpMem hAfinite hτsupp hvsupp hτ00 hparity b deg hb B' cor' hIn
    (hAll N b deg hb) a (fun s => bulkVPrime Y theta exponent character b deg B' cor' τ v a s.1 s.2)
    fun s k o => repr_bulkVPrime Y theta exponent character A hAfinite hexpFibFinite hexpMem τ v
      hτsupp hvsupp hτ00 hparity b deg hb B' cor' hIn a k o s

/-- A family whose solution value is the left bulk derivative of the value of `v` is
`z ∂_a v + (∂_a τ) ⋆_τ v`. -/
theorem eq_bulkVPrime_of_solutionValue
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hchar0 : character 0 = 1)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hτ00 : τ 0 0 = 0)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (hout : OrdinaryFourierSolutionValue Y theta exponent character τ v out)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (a : J)
    {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (ρ : L × (J →₀ ℕ) →+ Γ) (hexp : ∀ d, d ≠ 0 → 0 < ρ (exponent d, 0))
    (hτρ : ∀ l m, τ l m ≠ 0 → 0 < ρ (l, m))
    (v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v' l m = 0)
    (hmin : ∀ U : Set (L × (J →₀ ℕ)), U.Nonempty →
      (∀ s ∈ U, (s.1, s.2 + Finsupp.single a 1) ∈ A ∨ v' s.1 s.2 ≠ 0) →
      ∃ s₀ ∈ U, ∀ s ∈ U, ρ s₀ ≤ ρ s)
    (hv' : OrdinaryFourierSolutionValue Y theta exponent character τ v'
      (fun l m z => fourierLeftBulkCoefficient theta a m •
        out l (m + Finsupp.single a 1) (z - 1))) :
    v' = bulkVPrime Y theta exponent character b deg B cor τ v a := by
  let V := bulkVPrime Y theta exponent character b deg B cor τ v a
  have hV := ordinaryFourierSolutionValue_bulkVPrime Y theta exponent character A τ v out hcharAdd
    hexpAdd hexpFibFinite hexpMem hAfinite hτsupp hvsupp hτ00 hparity hout b deg hb B cor hIn a
  have hVodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → V l m = 0 := fun l m h =>
    bulkVPrime_of_repeated Y theta exponent character b deg B cor τ v a l m h
  have hVsupp : ∀ s : L × (J →₀ ℕ), (s.1, s.2 + Finsupp.single a 1) ∉ A → V s.1 s.2 = 0 :=
    bulkVPrime_support Y theta exponent character A hAfinite hexpFibFinite hexpMem τ v hτsupp hvsupp
      hτ00 hparity b deg hb B cor hIn a
  have hexp0 : exponent 0 = 0 := by
    have h := hexpAdd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  exact ordinaryFourierSolutionValue_unique_of_order Y theta exponent hexp0 character hchar0 τ b deg hb
    ρ hexp hτρ v' V hodd hVodd (fun U hU hUA => hmin U hU fun s hs => (hUA s hs).elim Or.inr fun h =>
      Or.inl (by_contra fun hA => h (hVsupp s hA))) _ hv' hV

end HodgeAtoms
