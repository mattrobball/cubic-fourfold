module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.restricted_ample_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

/-- A nonzero effective curve class of a smooth closed subvariety stays nonzero in the ambient
variety. -/
theorem numericalInclusionPushforward_ne_zero
    {Z Y : SmoothProjectiveComplexVariety} (i : Z.scheme ⟶ Y.scheme) [IsClosedImmersion i]
    (hi : i ≫ Y.structureMap = Z.structureMap)
    (c : effectiveNumericalCurveClasses Z.structureMap) (hc : c ≠ 0) :
    numericalInclusionPushforward i hi c ≠ 0 := by
  intro h0
  let _ : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
  let _ : IsGrothendieckProjective (Y.scheme ↘ Spec (.of ℂ)) :=
    smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨H, hH⟩ := HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  obtain ⟨hZ, hdegree⟩ := restrictedAmpleProjectionFormula i hi H hH
  have hpos := positiveEnergyOnEffectiveNumericalClasses Z _
    (smoothProjectiveComplexVariety_isGrothendieckProjective Z) hZ c hc
  rw [hdegree c, h0, map_zero] at hpos
  exact lt_irrefl _ hpos

end HodgeAtoms
