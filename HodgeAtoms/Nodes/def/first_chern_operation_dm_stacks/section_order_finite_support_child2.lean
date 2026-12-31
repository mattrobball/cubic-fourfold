module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_independent
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_independent

/-!
# Section orders are chartwise divisor coefficients

This identifies the order on a stack with the coefficient of the scheme divisor in any chart
datum over the integral closed substack.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The order along an integral closed substack is the coefficient of the scheme divisor in any
section-order chart datum over that substack. -/
@[blueprint "def.first_chern_operation_dm_stacks.section_order_finite_support_child2"]
theorem sectionOrderFiniteSupport_child2
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source)
    (c : sectionOrderChartData Y W a M s hs D)
    [IsIntegral c.etale.U] [IsLocallyNoetherian c.etale.U]
    [SheafOfModules.isInvertible c.etale.U c.triv.Mchart] :
    sectionOrder Y W a M s hs D =
      HodgeAtoms.Chow.rationalSectionDivisor c.triv.Mchart c.triv.e c.triv.hDense c.etale.u := by
  exact sectionOrderChartData_independent Y W a M s hs D _ c

end HodgeAtoms.Stack.IntegralSubstack
