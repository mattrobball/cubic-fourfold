module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_cocycle_public.RelativeConeComparisonCocycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_witness_public.RelativeConeCanonicalComparisonWitnessData

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Local cone images agree on overlaps and commute with étale refinement. -/
def RelativeConeChartOverlapClause {Base : Scheme.{0}} {X : StackInGroupoids.{0}}
    (base : StackOver Base) (p : StackInGroupoids.Hom X base.X)
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (localData : RelativeConeLocalInclusions model)
    (hS : IsAlgebraicStack base.X)
    (a : SmoothAtlas base.X.toSchPseudofunctor) : Prop :=
  (∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b c : RelativeConeChartLift (p := p) w),
    saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (localData.j b.chart).φ
      (coneNormalOver model.projection b)) =
    saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (localData.j c.chart).φ
      (coneNormalOver model.projection c))) ∧
  (∀ {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (r : W' ⟶ W) (hr : Etale r) (b : RelativeConeChartLift (p := p) w),
    coneRefinementData model.projection localData.Q (fun c => (localData.j c).φ) b r hr)

end HodgeAtoms.Stack
