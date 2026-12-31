module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

/-- A smooth projective complex variety has an ample real divisor class. -/
theorem smoothProjectiveComplexVariety_exists_ample (Y : SmoothProjectiveComplexVariety) :
    Nonempty (AmpleRealDivisorClass Y.scheme) := by
  have hP := smoothProjectiveComplexVariety_isGrothendieckProjective Y
  let : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  let : IsGrothendieckProjective (Y.scheme ↘ Spec (.of ℂ)) := hP
  obtain ⟨H, hH⟩ := projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  exact ⟨⟨1, Nat.one_pos, fun _ => H, fun _ => hH, fun _ => 1, fun _ => one_pos⟩⟩

end HodgeAtoms
