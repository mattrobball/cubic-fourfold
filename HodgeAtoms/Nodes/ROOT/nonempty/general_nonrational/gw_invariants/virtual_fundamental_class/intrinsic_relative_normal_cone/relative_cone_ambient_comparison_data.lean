module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An étale map between embedding charts with a compatible smooth map of
their ambient schemes over the target stack. -/
@[blueprint "HodgeAtoms.Stack.RelativeConeAmbientComparisonData"]
structure RelativeConeAmbientComparisonData
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (chart chart' : RelativeConeEmbeddingChart p) where
  /-- The étale chart-to-chart map from the second chart to the first. -/
  chartMap : chart'.U ⟶ chart.U
  /-- This chart map is étale. -/
  chartEtale : Etale chartMap
  /-- The map of ambient schemes. -/
  ambientMap : chart'.P ⟶ chart.P
  /-- The ambient map is smooth. -/
  ambientSmooth : Smooth ambientMap
  /-- The ambient map restricts to the chart map. -/
  commutingSquare :
    chart'.i ≫ ambientMap = chartMap ≫ chart.i
  /-- The ambient map identifies the two maps to the target stack. -/
  overTarget :
    let target₀ : (schemeStack chart.P).toSchPseudofunctor ⟶
      S.toSchPseudofunctor := chart.toTarget
    let target₁ : (schemeStack chart'.P).toSchPseudofunctor ⟶
      S.toSchPseudofunctor := chart'.toTarget
    (schemeStackMap ambientMap) ≫ target₀ ≅ target₁

end HodgeAtoms.Stack
