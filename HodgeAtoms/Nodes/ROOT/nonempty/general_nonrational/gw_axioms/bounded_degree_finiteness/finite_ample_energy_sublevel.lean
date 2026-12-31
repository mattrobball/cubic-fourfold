module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf

public section

open AlgebraicGeometry

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

/-- Effective numerical curve classes of bounded ample line-bundle energy form a finite set. -/
theorem finite_ampleEnergy_sublevel
    (Y : SmoothProjectiveComplexVariety) (hP : IsGrothendieckProjective Y.structureMap)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A) (E : ℝ) :
    {d : effectiveNumericalCurveClasses Y.structureMap |
      energyOnEffectiveNumericalClasses Y.structureMap A d ≤ E}.Finite := by
  let ω : AmpleRealDivisorClass Y.scheme :=
    { count := 1
      count_pos := Nat.one_pos
      lineBundle := fun _ => A
      lineBundle_ample := fun _ => hA
      coefficient := fun _ => 1
      coefficient_pos := fun _ => zero_lt_one }
  refine (boundedAmpleEnergySupport Y hP ω E).subset ?_
  intro d hd
  simpa [ω, ampleCurveEnergy, energyOnEffectiveNumericalClasses] using hd

end HodgeAtoms
