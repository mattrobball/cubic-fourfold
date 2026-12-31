module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Chow (mem_pointsOfDimension pointsOfDimension)

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

open cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group (curveEquivalence oneCycleGroup)


/-- The effective monoid for the Euler-degree pairing of a proper scheme over a field. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid"]
noncomputable def effectiveNumericalCurveClasses {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] :=
  letI : Y.Over (Spec (.of k)) := ⟨f⟩
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  effectiveNumericalCurveClassesOverField Y
    (cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
