module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_coeff
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.unique
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.finite_cone
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- If `out` is the solution value of `v`, and the fundamental solution satisfies the divisor equation
for the class `D` with the weight `η` of the curve classes, then the weight of the Novikov exponent
acting on `out`, one loop mode higher, plus the product with `D`, is the solution value of the divisor
derivative `z η v + (η τ + D) ⋆_τ v`. -/
theorem ordinaryFourierSolutionValue_divisor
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
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hDiv : ∀ (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (n : ℕ),
      ∑ i, b.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ) •
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d (P + Finsupp.single i 1) (n + 1)) =
        η (exponent d) • genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P (n + 1) +
        D * genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P n) :
    OrdinaryFourierSolutionValue Y theta exponent character τ
      (divisorVPrime Y theta exponent character b deg B cor η D τ v)
      (fun l m z => η l • out l m (z - 1) + D * out l m z) := by
  have hraw := hout
  rw [ordinaryFourierSolutionValue_def_rawTerm] at hraw
  obtain ⟨B', cor', hIn', hAll⟩ := hraw
  obtain ⟨rfl, rfl⟩ := ordinaryFundamentalSolutionInputs_unique Y B' B cor' cor hIn' hIn
  exact ordinaryFourierSolutionValue_divisorVPrime Y theta exponent character A τ v out hcharAdd
    hexpAdd hexpFibFinite hexpMem hAfinite hτsupp hvsupp hτ00 hparity b deg hb B' cor' hIn
    (hAll N b deg hb) η D hDiv

/-- For Novikov exponents in a cone with a positive weight and finite sublevel sets: a family over the
cone whose solution value is the divisor derivative of the value of `v` is
`z η v + (η τ + D) ⋆_τ v`. -/
theorem eq_divisorVPrime_of_cone
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (cone : AddSubmonoid L) (φ : L →+ ℝ) (hφpos : ∀ l ∈ cone, l ≠ 0 → 0 < φ l)
    (hφfin : ∀ B : ℝ, {l | l ∈ cone ∧ φ l ≤ B}.Finite)
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpZero : ∀ d, exponent d = 0 → d = 0)
    (hexpFib : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, exponent d ∈ cone)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτsupp : ∀ l m, l ∉ cone → τ l m = 0) (hτ00 : τ 0 0 = 0)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (v v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hv : ∀ l m, l ∉ cone → v l m = 0) (hv' : ∀ l m, l ∉ cone → v' l m = 0)
    (hodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v' l m = 0)
    (hout : OrdinaryFourierSolutionValue Y theta exponent (fun _ => 1) τ v out)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hDiv : ∀ (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (n : ℕ),
      ∑ i, b.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ) •
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d (P + Finsupp.single i 1) (n + 1)) =
        η (exponent d) • genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P (n + 1) +
        D * genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P n)
    (hout' : OrdinaryFourierSolutionValue Y theta exponent (fun _ => 1) τ v'
      (fun l m z => η l • out l m (z - 1) + D * out l m z)) :
    v' = divisorVPrime Y theta exponent (fun _ => 1) b deg B cor η D τ v := by
  have hA : ∀ (l : L) (m : J →₀ ℕ), (l, m) ∉ cone.prod ⊤ → l ∉ cone := fun l m h hl =>
    h (AddSubmonoid.mem_prod.mpr ⟨hl, trivial⟩)
  have hAm : ∀ d, (exponent d, (0 : J →₀ ℕ)) ∈ cone.prod ⊤ := fun d =>
    AddSubmonoid.mem_prod.mpr ⟨hexpMem d, trivial⟩
  have hfin := finite_lists_prod_cone (J := J) cone φ hφpos hφfin
  have hexp0 : exponent 0 = 0 := by
    have h := hexpAdd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hV := ordinaryFourierSolutionValue_divisor Y theta exponent (fun _ => 1) (cone.prod ⊤) τ v out
    (fun _ _ => (one_mul _).symm) hexpAdd hexpFib hAm hfin (fun l m h => hτsupp l m (hA l m h))
    (fun l m h => hv l m (hA l m h)) hτ00 hparity hout b deg hb B cor hIn η D hDiv
  exact ordinaryFourierSolutionValue_unique_of_cone Y theta exponent (fun _ => 1) rfl cone φ hφpos hφfin
    hexp0 hexpZero hexpMem τ hτsupp hτ00 b deg hb v' _ hv'
    (fun l m hl => divisorVPrime_support Y theta exponent (fun _ => 1) (cone.prod ⊤) hfin hexpFib hAm τ v
      (fun l m h => hτsupp l m (hA l m h)) (fun l m h => hv l m (hA l m h)) hτ00 b deg B cor hIn η D l m
      fun h => hl (AddSubmonoid.mem_prod.mp h).1)
    hodd (fun l m h => divisorVPrime_of_repeated Y theta exponent (fun _ => 1) b deg B cor η D τ v l m h)
    _ hout' hV

end HodgeAtoms
