module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The left Fourier coefficient of an even variable at a monomial without repeated odd variables. -/
theorem fourierLeftBulkCoefficient_of_even {J : Type*} [LinearOrder J] (θ : J → ℤ) (a : J)
    (ha : ¬ Odd (θ a)) (m : J →₀ ℕ) (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    fourierLeftBulkCoefficient θ a m = (m a : ℤ) + 1 := by
  rw [fourierLeftBulkCoefficient_of_not_repeated, ite_eq_right ha, pow_zero, one_mul]
  rintro ⟨i, hi, hlt⟩
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  rw [Finsupp.single_eq_of_ne hia, add_zero] at hlt
  exact absurd (hm i hi) (not_le.mpr hlt)

variable (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ t, ∃ c, b t = DirectSum.of _ (deg t) c)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)

include hIn hb in
/-- Every value `M(τ)v` is the value in the ring of families. -/
theorem OrdinaryFourierSolutionValue.eq_familyValue
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    {τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    {v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0) (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (h : OrdinaryFourierSolutionValue Y theta exponent character τ v out)
    (l : L) (m : J →₀ ℕ) (z : ℤ) :
    out l m z =
      familyValue (familyTwist theta A hA) (novikovSeries theta A hA exponent character)
        (basisSolution Y B cor b deg) b (fun s => τ s.1 s.2) (fun s => v s.1 s.2) (l, m) z := by
  obtain ⟨B', cor', hIn', hv⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y theta exponent character τ v out).mp h
  obtain ⟨rfl, rfl⟩ := (ordinaryFundamentalSolutionInputs_unique_and_unit Y).1 B B' cor cor' hIn hIn'
  exact eq_familyValue_of_rawTerm Y B cor b deg theta exponent character A hA hexpMem τ v out
    hτsupp hvsupp (hv N b deg hb) l m z

end HodgeAtoms
