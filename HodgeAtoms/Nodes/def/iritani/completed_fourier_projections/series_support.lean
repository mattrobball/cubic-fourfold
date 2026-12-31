module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.support
import Mathlib.Tactic.Linarith

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- A series whose nonzero coefficients have a support and a weight property vanishes outside the
support and is homogeneous. -/
@[blueprint "polynomial_series_support_and_weight"]
theorem polynomialSeries_support_and_weight {F L J : Type} [TopologicalSpace F] {C : Set L} {θ : J → ℤ}
    {w : ℤ} {weight : L → ℤ} {v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)}
    (h : ∀ l m (k n : ℕ), ((v l m).coeff k) n ≠ 0 → l ∈ C ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
      (n : ℤ) + 2 * (k : ℤ) + weight l + m.sum (fun j e => (e : ℤ) * θ j) = w) :
    (∀ l m, (l ∉ C ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → v l m = 0) ∧
      ∀ l m (k n : ℕ), ((v l m).coeff k) n ≠ 0 →
        weight l + m.sum (fun j e => (e : ℤ) * θ j) + 2 * (k : ℤ) + n = w := by
  refine ⟨fun l m hlm => ?_, fun l m k n hn => ?_⟩
  · refine Polynomial.ext fun k => DFinsupp.ext fun n => ?_
    by_contra hne
    obtain ⟨h1, h2, -⟩ := h l m k n (fun h0 => hne (h0.trans (by simp)))
    rcases hlm with h3 | ⟨j, h3, h4⟩
    · exact h3 h1
    · exact absurd (h2 j h3) (by omega)
  · have := (h l m k n hn).2.2
    linarith

/-- A solution value and its input vanish outside the cone that contains the exponents, the support
of the primary parameter and the support of the input. The support conditions are given in the form
in which the parameters and the values of the inputs provide them. -/
theorem ordinaryFourierSolutionValue_support (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] {θ : J → ℤ} {C : AddSubmonoid L}
    {exponent : effectiveNumericalCurveClasses Y.structureMap → L} (hexp : ∀ d, exponent d ∈ C)
    {character : effectiveNumericalCurveClasses Y.structureMap → ℂ}
    {τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (hτ : ∀ l m, l ∉ C → τ l m = 0)
    {v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    (hv : ∀ l m, (l ∉ C ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → v l m = 0)
    {out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionValue Y θ exponent character τ v out) :
    ∀ l m, l ∉ C → v l m = 0 ∧ ∀ z, out l m z = 0 :=
  fun l m hl => ⟨hv l m (Or.inl hl), fun z => ordinaryFourierSolutionValue_eq_zero_of_not_mem Y θ C
    exponent hexp character τ hτ v (fun l m hl => hv l m (Or.inl hl)) out h l m z hl⟩

end HodgeAtoms
