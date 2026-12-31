module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data

@[expose] public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u


/-- Chart data for the order of a rational section along an integral closed substack. -/
@[blueprint "def.first_chern_operation_dm_stacks.section_order_chart_data"]
theorem sectionOrderChartData_exists
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source) :
    Nonempty (sectionOrderChartData Y W a M s hs D) := by
  obtain ⟨c⟩ := sectionOrderChartEtale_exists Y W a D
  obtain ⟨c2⟩ := sectionOrderChartTrivialization_exists Y W a M s hs D c
  obtain ⟨c3⟩ := sectionOrderChartPulled_exists Y W a M s hs D c c2
  exact ⟨{ etale := c, triv := c2, pulledData := c3 }⟩

end HodgeAtoms.Stack.IntegralSubstack
