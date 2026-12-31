module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety) (ω : AmpleRealDivisorClass Y.scheme)

/-- The ample energy of a nonzero effective curve class is positive. -/
theorem effectiveCurveEnergy_pos (q : effectiveNumericalCurveClasses Y.structureMap) (hq : q ≠ 0) :
    0 < ((ampleCurveEnergy Y.structureMap ω).comp
      (effectiveNumericalCurveClasses Y.structureMap).subtype) q :=
  (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite Y.structureMap ω).1 q hq

/-- The ample energy of an effective curve class is not negative. -/
theorem effectiveCurveEnergy_nonneg (q : effectiveNumericalCurveClasses Y.structureMap) :
    0 ≤ ((ampleCurveEnergy Y.structureMap ω).comp
      (effectiveNumericalCurveClasses Y.structureMap).subtype) q := by
  by_cases hq : q = 0
  · rw [hq, map_zero]
  · exact (effectiveCurveEnergy_pos Y ω q hq).le

/-- Only finitely many effective curve classes have ample energy below a bound. -/
theorem effectiveCurveEnergy_finite (B : ℝ) :
    {q : effectiveNumericalCurveClasses Y.structureMap | ((ampleCurveEnergy Y.structureMap ω).comp
      (effectiveNumericalCurveClasses Y.structureMap).subtype) q < B}.Finite :=
  (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite Y.structureMap ω).2 B

end HodgeAtoms
