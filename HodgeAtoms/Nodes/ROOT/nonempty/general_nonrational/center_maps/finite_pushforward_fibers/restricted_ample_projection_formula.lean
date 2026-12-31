module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.ample_pullback_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

/-- The restricted ample sheaf gives the same curve energy as pushing forward an
effective class and evaluating against the original ample sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.restricted_ample_projection_formula"]
theorem restrictedAmpleProjectionFormula
    {Z Y : SmoothProjectiveComplexVariety} (i : Z.scheme ⟶ Y.scheme) [IsClosedImmersion i]
    (hi : i ≫ Y.structureMap = Z.structureMap)
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hH : HodgeAtoms.IsAmple Y.scheme H) :
    let HZ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj H
    HodgeAtoms.IsAmple Z.scheme HZ ∧
      ∀ δ : effectiveNumericalCurveClasses Z.structureMap,
        energyOnEffectiveNumericalClasses Z.structureMap HZ δ =
          energyOnEffectiveNumericalClasses Y.structureMap H (numericalInclusionPushforward i hi δ) := by
  intro HZ
  refine ⟨HodgeAtoms.amplePullbackClosedImmersion i H hH, ?_⟩
  rintro ⟨δ, hδ⟩
  change (degreeOnNumericalQuotient Z.structureMap HZ δ : ℝ) =
    (degreeOnNumericalQuotient Y.structureMap H
      (HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward i hi δ) : ℝ)
  clear hδ
  induction δ using QuotientAddGroup.induction_on with
  | H z =>
    exact congrArg (fun n : ℤ => (n : ℝ)) (properCurvePushforwardProjectionFormula i hi H z).1.symm

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
