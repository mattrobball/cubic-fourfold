module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_public.sectionOrderChartPulled

@[expose] public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

structure sectionOrderChartData
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source) where
  etale : sectionOrderChartEtale Y W a D
  triv : sectionOrderChartTrivialization Y W a M s hs D etale
  pulledData : sectionOrderChartPulled Y W a M s hs D etale triv


end HodgeAtoms.Stack.IntegralSubstack
