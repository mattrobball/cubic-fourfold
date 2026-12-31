module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Quantum.NumericalDegreeSeparation
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Torsion
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing

@[expose] public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain

/-- Pairing with every invertible sheaf embeds the numerical curve group in a product
of copies of the torsion-free group of integers. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.numerical_classes_torsion_free"]
theorem numericalCurveClasses_torsionFree (Y : SmoothProjectiveComplexVariety) :
    IsAddTorsionFree (oneCycleGroup Y.scheme ⧸
      (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme, (oneCyclePairing Y.structureMap L).ker)) := by
  exact Function.Injective.isAddTorsionFree
    (AddMonoidHom.pi (degreeOnNumericalQuotient Y.structureMap))
    (degreeOnNumericalQuotient_jointly_injective Y)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain
