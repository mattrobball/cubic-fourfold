module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group (curveEquivalence)

/-- The numerical class of the cycle of an integral curve (a point of height one) on a proper
scheme over a field lies in the effective monoid. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class"]
theorem curveCycle_mem_effectiveNumericalCurveClasses {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (x : Y) (hx : Order.height x = 1) :
    letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
    QuotientAddGroup.mk ((curveEquivalence Y).symm (Finsupp.single ⟨x, hx⟩ 1)) ∈
      effectiveNumericalCurveClasses f := by
  rw [effectiveNumericalCurveClasses_eq]
  rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClassesOverField_def]
  apply AddSubmonoid.subset_closure
  exact ⟨⟨x, TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨1, hx, rfl⟩⟩, rfl⟩

end HodgeAtoms
