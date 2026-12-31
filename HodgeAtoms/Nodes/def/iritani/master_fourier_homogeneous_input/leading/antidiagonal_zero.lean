module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import Mathlib.Algebra.Order.Antidiag.Prod

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false

/-- The Chern multiplier at `−1` is the factor at `0`. -/
theorem iritaniChernMultiplier_neg_one {R : Type} [CommMonoid R] (factor : ℤ → Rˣ) :
    iritaniChernMultiplier factor (-1) = factor 0 := by
  have hIoc : Finset.Ioc (-1 : ℤ) 0 = {0} := by decide
  simp [iritaniChernMultiplier, hIoc]

/-- The Chern multiplier at `1` is the inverse of the factor at `1`. -/
theorem iritaniChernMultiplier_one {R : Type} [CommMonoid R] (factor : ℤ → Rˣ) :
    iritaniChernMultiplier factor 1 = (factor 1)⁻¹ := by
  have hIoc : Finset.Ioc (0 : ℤ) 1 = {1} := by decide
  simp [iritaniChernMultiplier, hIoc]

/-- Two effective numerical curve classes summing to zero are both zero, by
positivity of the ample energy. -/
theorem effectiveNumericalCurveClasses_eq_zero_of_add_eq_zero
    (Y : SmoothProjectiveComplexVariety) (ω : AmpleRealDivisorClass Y.scheme)
    {a b : effectiveNumericalCurveClasses Y.structureMap} (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  let E := (ampleCurveEnergy Y.structureMap ω).comp
    (effectiveNumericalCurveClasses Y.structureMap).subtype
  have hpos := (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite
    Y.structureMap ω).1
  have hE : E a + E b = 0 := by
    have h2 := congrArg E h
    simpa [E] using h2
  have hnonneg : ∀ x : effectiveNumericalCurveClasses Y.structureMap, 0 ≤ E x := by
    intro x
    by_cases hx : x = 0
    · simp [E, hx]
    · exact (hpos x hx).le
  have ha0 : E a = 0 := by
    have h1 := hnonneg a
    have h2 := hnonneg b
    linarith
  have hb0 : E b = 0 := by
    have h2 := hnonneg b
    linarith [ha0]
  constructor
  · by_contra hne
    exact (ne_of_gt (hpos a hne)) ha0
  · by_contra hne
    exact (ne_of_gt (hpos b hne)) hb0

end HodgeAtoms
