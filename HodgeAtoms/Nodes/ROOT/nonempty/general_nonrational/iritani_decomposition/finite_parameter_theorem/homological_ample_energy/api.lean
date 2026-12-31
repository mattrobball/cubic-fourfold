module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_ample_energy
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_ample_energy

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree_nonneg_of_ample

public section

open CategoryTheory AlgebraicGeometry

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

/-- The ample energy of an effective integral homology curve class is the
weighted sum of its homological degrees. -/
theorem homologicalAmpleEnergy_apply (Y : SmoothProjectiveComplexVariety)
    (ω : AmpleRealDivisorClass Y.scheme)
    (β : ↥(projectiveEffectiveCurveHomology Y.over)) :
    homologicalAmpleEnergy Y ω β = ∑ i : Fin ω.count,
      ω.coefficient i *
        ((homologicalCurveDegree Y (ω.lineBundle i) β : ℤ) : ℝ) := by
  rfl

/-- The ample energy of an effective integral homology curve class is
nonnegative. -/
theorem homologicalAmpleEnergy_nonneg (Y : SmoothProjectiveComplexVariety)
    (ω : AmpleRealDivisorClass Y.scheme)
    (β : ↥(projectiveEffectiveCurveHomology Y.over)) :
    0 ≤ homologicalAmpleEnergy Y ω β := by
  rw [homologicalAmpleEnergy_apply]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (ω.coefficient_pos i).le
  exact_mod_cast homologicalCurveDegree_nonneg_of_ample Y (ω.lineBundle i)
    (ω.lineBundle_ample i) β

end HodgeAtoms
