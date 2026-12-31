module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_projection_formula
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward


@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The degree of a pullback line bundle on a numerical curve class is the degree of the
original line bundle on the proper pushforward. -/
@[blueprint "quotient_projection_formula"]
theorem quotientProjectionFormula
    {K : Type*} [Field K] {V W : Scheme}
    {v : V ⟶ Spec (CommRingCat.of K)} {w : W ⟶ Spec (CommRingCat.of K)}
    [IsProper v] [IsProper w]
    (f : V ⟶ W) [IsProper f] (hbase : f ≫ w = v)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (β : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V
      ⧸ (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing v L).ker)) :
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient v ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M) β =
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient w M
        (HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward f hbase β) := by
  classical
  letI : DecidableEq V := Classical.decEq V
  letI : DecidableEq W := Classical.decEq W
  refine QuotientAddGroup.induction_on β ?_
  intro z
  simp only [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient,
    QuotientAddGroup.lift_mk']
  simp only [HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward,
    QuotientAddGroup.map_mk']
  exact (HodgeAtoms.BlowupCoefficientRings.properCyclePairing_projection_formula
    f hbase M z).symm

end HodgeAtoms
