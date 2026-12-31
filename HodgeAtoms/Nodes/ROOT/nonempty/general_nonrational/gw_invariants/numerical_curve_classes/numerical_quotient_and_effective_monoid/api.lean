module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group_public.curveEquivalence
public import TauCeti.AlgebraicGeometry.Chow.Basic
public section
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Chow (mem_pointsOfDimension pointsOfDimension)
namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group (curveEquivalence oneCycleGroup)
theorem effectiveNumericalCurveClassesOverField_def (Y : Scheme) [CompactSpace Y] (degree : TauCeti.AlgebraicGeometry.InvertibleSheaf Y → oneCycleGroup Y →+ ℤ) :
    effectiveNumericalCurveClassesOverField Y degree = AddSubmonoid.closure (Set.range fun x : pointsOfDimension Y 1 => (QuotientAddGroup.mk' (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y, (degree L).ker)) ((curveEquivalence Y).symm (Finsupp.single ⟨x.val, (by obtain ⟨n, hheight, hn⟩ := mem_pointsOfDimension.mp x.property; have hn' : n = 1 := Int.ofNat.inj hn; simpa [hn'] using hheight : Order.height x.val = 1)⟩ 1))) := by rfl
end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
