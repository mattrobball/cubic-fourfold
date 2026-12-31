module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Unfolding equation for `effectiveNumericalCurveClasses` in terms of
`effectiveNumericalCurveClassesOverField` and `oneCyclePairing`. -/
theorem effectiveNumericalCurveClasses_eq {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] :
    effectiveNumericalCurveClasses f =
      letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
      effectiveNumericalCurveClassesOverField Y
        (cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f) := by
  unfold effectiveNumericalCurveClasses
  rfl

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
