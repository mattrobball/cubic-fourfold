module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_public.sectionOrderChartData_exists

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The integer order of a rational section along an integral closed substack of the normalization
of a Deligne-Mumford stack. -/
@[blueprint "def.first_chern_operation_dm_stacks.section_order"]
noncomputable def sectionOrder
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source) : ℤ := by
  let c := Classical.choice (private_decl% (sectionOrderChartData_exists Y W a M s hs D))
  letI : IsIntegral c.etale.U := c.etale.hIntegral
  letI : IsLocallyNoetherian c.etale.U := c.etale.hLocallyNoetherian
  letI : SheafOfModules.isInvertible c.etale.U c.triv.Mchart := c.triv.hInvertible
  exact HodgeAtoms.Chow.rationalSectionDivisor c.triv.Mchart c.triv.e c.triv.hDense c.etale.u

end HodgeAtoms.Stack.IntegralSubstack
