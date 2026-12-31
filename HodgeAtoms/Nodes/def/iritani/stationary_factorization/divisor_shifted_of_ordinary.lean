module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import Mathlib.Order.Defs.LinearOrder
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.api

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- Changing the constant term of a series at the origin produces a series satisfying the
divisor-shifted evaluation condition, provided the shifted series admits an ordinary
evaluation with the given character. -/
theorem divisorShiftedFourierSolutionValue_of_ordinary
    (Z : SmoothProjectiveComplexVariety) {J : Type} [LinearOrder J]
    (bulkDegree : J → ℤ) (h : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
    (pairing : effectiveNumericalCurveClasses Z.structureMap → ℂ)
    (τ₀ : effectiveNumericalCurveClasses Z.structureMap × ℤ → (J →₀ ℕ) →
      OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
    (v : effectiveNumericalCurveClasses Z.structureMap × ℤ → (J →₀ ℕ) →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
    (mid out : effectiveNumericalCurveClasses Z.structureMap × ℤ → (J →₀ ℕ) → ℤ →
      OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
    (h0 : τ₀ 0 0 = 0)
    (hord : OrdinaryFourierSolutionValue Z bulkDegree (fun d => (d, 0))
      (fun d => Complex.exp (pairing d)) τ₀ v mid)
    (hconv : ∀ l m p, (Function.support fun k : ℕ =>
        ((k.factorial : ℂ)⁻¹ • h ^ k) * mid l m (p + (k : ℤ))).Finite ∧
      out l m p = ∑ᶠ k : ℕ, ((k.factorial : ℂ)⁻¹ • h ^ k) * mid l m (p + (k : ℤ))) :
    DivisorShiftedFourierSolutionValue Z bulkDegree (fun d => (d, 0)) h pairing
      (Function.update τ₀ 0 (Function.update (τ₀ 0) 0 h)) v out := by
  rw [show DivisorShiftedFourierSolutionValue Z bulkDegree (fun d => (d, 0)) h pairing
      (Function.update τ₀ 0 (Function.update (τ₀ 0) 0 h)) v out ↔ _ from
    divisorShiftedFourierSolutionValue_def Z bulkDegree (fun d => (d, 0)) h pairing _ v out]
  refine ⟨?_, mid, ?_, hconv⟩
  · rw [Function.update_self, Function.update_self]
  · have heq : (fun l m => if l = 0 ∧ m = 0 then
        Function.update τ₀ 0 (Function.update (τ₀ 0) 0 h) l m - h else
          Function.update τ₀ 0 (Function.update (τ₀ 0) 0 h) l m) = τ₀ := by
      funext l m
      by_cases hl0 : l = 0
      · subst hl0
        by_cases hm : m = 0
        · subst hm
          rw [ite_eq_left ⟨rfl, rfl⟩, Function.update_self, Function.update_self, sub_self, h0]
        · rw [ite_eq_right (fun h => hm h.2), Function.update_self, Function.update_of_ne hm]
      · rw [ite_eq_right (fun h => hl0 h.1), Function.update_of_ne hl0]
    have := hord
    rw [← heq] at this
    convert this using 1
    funext l m
    by_cases h : l = 0 ∧ m = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]

end HodgeAtoms
