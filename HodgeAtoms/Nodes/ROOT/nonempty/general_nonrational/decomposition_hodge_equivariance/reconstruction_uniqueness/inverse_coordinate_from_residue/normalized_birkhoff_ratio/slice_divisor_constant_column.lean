module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_first_coefficient
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.low_loop_powers

public noncomputable section
open AlgebraicGeometry TauCeti CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum
namespace HodgeAtoms


/-- The divisor star on a constant column reads the weighted first coefficient
away from zero weight, plus the classical cup product at the origin. -/
@[blueprint "HodgeAtoms.sliceDivisor_constant_column"]
theorem sliceDivisor_constant_column
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {Λ J : Type} [AddCommGroup Λ] [LinearOrder J] [Fintype J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → (Λ × ℤ))
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid ((Λ × ℤ) × (J →₀ ℕ)))
    (τ : (Λ × ℤ) → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpFibFinite : ∀ x : (Λ × ℤ), {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hAfinite : ∀ x ∈ A, {fs : List ((Λ × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hτ00 : τ 0 0 = 0)
    (hparity : ∀ (l : (Λ × ℤ)) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (hex : exponent 0 = 0) (hch : character 0 = 1)
    {K : Type} [Fintype K] [Nonempty K]
    (basis : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : K → ℕ) (hδ : ∀ i, ∃ x, basis i = DirectSum.of _ (δ i) x)
    (col : K → (Λ × ℤ) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hc : ∀ i, OrdinaryFourierSolutionValue Y theta exponent character τ
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (basis i) else 0) (col i))

    (p : J → ZMod 2) (hp : ∀ a, Odd (theta a) ↔ p a = 1)
    (η : (Λ × ℤ) →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hdiv : ∀ (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (n : ℕ),
      ∑ i, b.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ) •
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d (P + Finsupp.single i 1) (n + 1)) =
        η (exponent d) • genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P (n + 1) +
        D * genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P n)
    (i j : K) (l : Λ × ℤ) (m : J →₀ ℕ) (hm : OddSquarefree p m)
    (t : ℂ) (hfirst : η l ≠ 0 → basis.repr (col j l m (-1)) i = t) :
    let unit (l : Λ × ℤ) (m : J →₀ ℕ) :=
      if l = 0 ∧ m = 0 then Polynomial.C (basis j) else 0
    basis.repr ((bulkStarFamily Y theta exponent character b deg B cor τ 0
      (divisorLetterFamily η D τ) unit l m).coeff 0) i =
      η l * t + if l = 0 ∧ m = 0 then basis.repr (D * basis j) i else 0 := by
  intro unit
  have heq (r : K) : (fun (x : Λ × ℤ) (u : J →₀ ℕ) =>
      if x = 0 ∧ u = 0 then Polynomial.C (basis r) else 0) =
      fun x u => @ite _ (x = 0 ∧ u = 0)
        (@instDecidableAnd _ _ (Classical.propDecidable (x = 0)) (inferInstanceAs (Decidable (u = 0))))
        (Polynomial.C (basis r)) 0 := by
    funext x u
    by_cases hh : x = 0 ∧ u = 0 <;> simp [hh]
  have hcol := (connection_constant_eq_firstCoefficient Y theta exponent character A τ
    hcharAdd hexpAdd hexpFibFinite hexpMem hAfinite hτsupp hτ00 hparity b deg hb B cor
    hIn hex hch basis δ hδ col (fun r => by rw [← heq r]; exact hc r) j).2 η D hdiv l m
  have hn : ¬ ∃ r, Odd (theta r) ∧ 1 < m r := by
    rintro ⟨r,hr,h⟩
    exact (not_lt_of_ge (oddSquarefree_iff.mp hm r ((hp r).mp hr))) h
  rw [divisorVPrime_of_not_repeated Y theta exponent character b deg B cor η D τ _ l m hn,
    Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add] at hcol
  have hz := ordinaryFourierSolutionValue_loop_zero Y theta exponent hex character hch τ
    (basis j) (col j) (by rw [← heq j]; exact hc j) l m
  unfold unit
  rw [heq j, hcol, hz, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  · by_cases h : η l = 0
    · simp [h]
    rw [hfirst h]
  · by_cases h : l = 0 ∧ m = 0 <;> simp [h]
end HodgeAtoms
