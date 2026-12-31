module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.etale_chart_normality

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For any normalization datum `N` of an integral closed substack `W` of `X`, every representable
étale scheme chart `p : h_U ⟶ N.source.X` has `U` normal (recovered from `N.normal` via
`etale_chart_normality`). -/
@[blueprint "def.stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart"]
theorem normalizationDatum.normal_etale_chart {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] {X : StackOver B} {W : IntegralClosedSubstack X}
    (N : normalizationDatum X W) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p) :
    IsNormalScheme U :=
  (etale_chart_normality N.source N.sourceWhole N.source_is_whole).mp N.normal U p hEt

end HodgeAtoms.Stack.IntegralSubstack
