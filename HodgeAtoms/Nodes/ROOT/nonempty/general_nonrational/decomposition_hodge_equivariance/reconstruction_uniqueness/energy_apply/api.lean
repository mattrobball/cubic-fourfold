module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

universe u

namespace HodgeAtoms

/-- Evaluating `energyOnEffectiveNumericalClasses` returns the real cast of
`degreeOnNumericalQuotient`. -/
theorem energyOnEffectiveNumericalClasses_apply
    {k : Type u} [Field k] {V : Scheme.{u}}
    (f : V ⟶ Spec (.of k)) [IsProper f]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V)
    (β : effectiveNumericalCurveClasses f) :
    energyOnEffectiveNumericalClasses f L β =
      ((degreeOnNumericalQuotient f L β.1 : ℤ) : ℝ) := by
  rfl

end HodgeAtoms
