module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_atlas_chart_overlap_clause

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The canonical chart data clause for a cotangent normal sheaf chart model `model` and
relative local cone inclusions `localData` over a base stack `base` with algebraicity `hS` and
smooth atlas `a`: the target atlas of `model` is `a`, the chart quotients are the chosen
relative cone chart quotients, and the overlap clause `RelativeConeChartOverlapClause` holds. -/
def RelativeConeChartsCanonical {Base : Scheme.{0}} {X : StackInGroupoids.{0}}
    (base : StackOver Base) (p : StackInGroupoids.Hom X base.X)
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (localData : RelativeConeLocalInclusions model)
    (hS : IsAlgebraicStack base.X)
    (a : SmoothAtlas base.X.toSchPseudofunctor) : Prop :=
  model.targetAtlas = a ∧
  (∀ c, localData.chartQ c = (existsRelativeConeChartQuotient hS c a).choose) ∧
  RelativeConeChartOverlapClause base p model localData hS a

end HodgeAtoms.Stack
