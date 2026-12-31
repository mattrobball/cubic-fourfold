module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_atlas_chart_canonical
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_atlas_chart_canonical

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Constructor for `RelativeConeChartsCanonical`. -/
theorem RelativeConeChartsCanonical.intro {Base : Scheme.{0}} {X : StackInGroupoids.{0}}
    {base : StackOver Base} {p : StackInGroupoids.Hom X base.X}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    {model : CotangentNormalSheafCharts p pX} {localData : RelativeConeLocalInclusions model}
    {hS : IsAlgebraicStack base.X}
    {a : SmoothAtlas base.X.toSchPseudofunctor}
    (hAtlas : model.targetAtlas = a)
    (hQ : ∀ c, localData.chartQ c = (existsRelativeConeChartQuotient hS c a).choose)
    (hOverlap : RelativeConeChartOverlapClause base p model localData hS a) :
    RelativeConeChartsCanonical base p model localData hS a := by
  exact ⟨hAtlas, hQ, hOverlap⟩

/-- Projection: the target atlas of the chart model is the given smooth atlas. -/
theorem RelativeConeChartsCanonical.targetAtlas_eq {Base : Scheme.{0}} {X : StackInGroupoids.{0}}
    {base : StackOver Base} {p : StackInGroupoids.Hom X base.X}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    {model : CotangentNormalSheafCharts p pX} {localData : RelativeConeLocalInclusions model}
    {hS : IsAlgebraicStack base.X}
    {a : SmoothAtlas base.X.toSchPseudofunctor}
    (h : RelativeConeChartsCanonical base p model localData hS a) : model.targetAtlas = a :=
  h.1

/-- Projection: every chart quotient is the chosen relative cone chart quotient. -/
theorem RelativeConeChartsCanonical.chartQ_eq {Base : Scheme.{0}} {X : StackInGroupoids.{0}}
    {base : StackOver Base} {p : StackInGroupoids.Hom X base.X}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    {model : CotangentNormalSheafCharts p pX} {localData : RelativeConeLocalInclusions model}
    {hS : IsAlgebraicStack base.X}
    {a : SmoothAtlas base.X.toSchPseudofunctor}
    (h : RelativeConeChartsCanonical base p model localData hS a) :
    ∀ c, localData.chartQ c = (existsRelativeConeChartQuotient hS c a).choose :=
  h.2.1

/-- Projection: the overlap clause holds. -/
theorem RelativeConeChartsCanonical.overlapClause {Base : Scheme.{0}} {X : StackInGroupoids.{0}}
    {base : StackOver Base} {p : StackInGroupoids.Hom X base.X}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    {model : CotangentNormalSheafCharts p pX} {localData : RelativeConeLocalInclusions model}
    {hS : IsAlgebraicStack base.X}
    {a : SmoothAtlas base.X.toSchPseudofunctor}
    (h : RelativeConeChartsCanonical base p model localData hS a) :
    RelativeConeChartOverlapClause base p model localData hS a :=
  h.2.2

end HodgeAtoms.Stack
