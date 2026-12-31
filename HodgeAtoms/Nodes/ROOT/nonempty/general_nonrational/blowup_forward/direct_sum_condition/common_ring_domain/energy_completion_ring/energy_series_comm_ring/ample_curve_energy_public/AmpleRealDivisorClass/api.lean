module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

variable {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [IsProper f]

/-- The ample curve energy of an ample real divisor class at a numerical curve class is the
finite weighted sum of the degree pairings of its line-bundle summands, viewed in `ℝ`. -/
theorem ampleCurveEnergy_apply
    (ω : AmpleRealDivisorClass Y)
    (β : oneCycleGroup Y ⧸
      (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y, (oneCyclePairing f L).ker)) :
    ampleCurveEnergy f ω β = ∑ i : Fin ω.count,
      ω.coefficient i * ((degreeOnNumericalQuotient f (ω.lineBundle i) β : ℤ) : ℝ) := by
  rfl

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
