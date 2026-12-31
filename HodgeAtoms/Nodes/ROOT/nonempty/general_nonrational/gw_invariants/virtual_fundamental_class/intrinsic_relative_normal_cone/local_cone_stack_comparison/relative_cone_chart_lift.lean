module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A lift of a common refinement to an embedding chart, including its identification over X. -/
@[blueprint "relative_cone_chart_lift"]
structure RelativeConeChartLift {X S : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X S} {W : Scheme.{u}}
    (w : StackInGroupoids.Hom (schemeStack W) X) where
  /-- The embedding chart. -/
  chart : RelativeConeEmbeddingChart p
  /-- The map from the refinement scheme to the chart scheme. -/
  map : W ⟶ chart.U
  /-- The map to the chart scheme is étale. -/
  etale : Etale map
  /-- The two maps from the refinement scheme to the source stack agree up to this 2-isomorphism. -/
  overSource :
    let lift : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack chart.U).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap map
    let source : (schemeStack chart.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := chart.toSource
    let target : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor := w
    lift ≫ source ≅ target

end HodgeAtoms.Stack
