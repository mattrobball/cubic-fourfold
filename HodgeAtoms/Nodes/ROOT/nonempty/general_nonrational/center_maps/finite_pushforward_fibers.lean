module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.restricted_ample_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.finite_fiber_of_degree_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

/-- For a closed smooth center, each fiber of pushforward on effective numerical
curve classes is finite. -/
@[blueprint "ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers"]
theorem finitePushforwardFibers
    {Z Y : SmoothProjectiveComplexVariety} (i : Z.scheme ⟶ Y.scheme) [IsClosedImmersion i]
    (hi : i ≫ Y.structureMap = Z.structureMap) (β : effectiveNumericalCurveClasses Y.structureMap) :
    {δ : effectiveNumericalCurveClasses Z.structureMap | numericalInclusionPushforward i hi δ = β}.Finite := by
  let _ : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  let _ : IsGrothendieckProjective (Y.scheme ↘ Spec (.of ℂ)) :=
    smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨H, hH⟩ := HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  obtain ⟨hZ, hdegree⟩ := restrictedAmpleProjectionFormula i hi H hH
  let HZ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj H
  let hP := smoothProjectiveComplexVariety_isGrothendieckProjective Z
  let ω : AmpleRealDivisorClass Z.scheme :=
    { count := 1
      count_pos := by decide
      lineBundle := fun _ => HZ
      lineBundle_ample := fun _ => hZ
      coefficient := fun _ => 1
      coefficient_pos := fun _ => one_pos }
  have hfinite (E : ℝ) : {δ : effectiveNumericalCurveClasses Z.structureMap |
      energyOnEffectiveNumericalClasses Z.structureMap HZ δ ≤ E}.Finite := by
    simpa [ampleCurveEnergy, ω, energyOnEffectiveNumericalClasses] using
      HodgeAtoms.boundedAmpleEnergySupport Z hP ω E
  exact HodgeAtoms.finite_fiber_of_degree_bound _ _ (numericalInclusionPushforward i hi)
    (energyOnEffectiveNumericalClasses Z.structureMap HZ) (energyOnEffectiveNumericalClasses Y.structureMap H)
    hdegree hfinite β

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
