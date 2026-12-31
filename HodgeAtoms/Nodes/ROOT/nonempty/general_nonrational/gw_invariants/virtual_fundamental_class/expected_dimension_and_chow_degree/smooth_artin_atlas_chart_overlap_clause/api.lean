module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_atlas_chart_overlap_clause
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_atlas_chart_overlap_clause

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Unfolding equation for `RelativeConeChartOverlapClause`. -/
theorem relativeConeChartOverlapClause_iff {Base : Scheme.{0}} {X : StackInGroupoids.{0}}
    (base : StackOver Base) (p : StackInGroupoids.Hom X base.X)
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (localData : RelativeConeLocalInclusions model)
    (hS : IsAlgebraicStack base.X)
    (a : SmoothAtlas base.X.toSchPseudofunctor) :
    RelativeConeChartOverlapClause base p model localData hS a ↔
      (∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
        (b c : RelativeConeChartLift (p := p) w),
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (localData.j b.chart).φ
          (coneNormalOver model.projection b)) =
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (localData.j c.chart).φ
          (coneNormalOver model.projection c))) ∧
      (∀ {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
        (r : W' ⟶ W) (hr : Etale r) (b : RelativeConeChartLift (p := p) w),
        coneRefinementData model.projection localData.Q (fun c => (localData.j c).φ) b r hr) := by
  rfl

end HodgeAtoms.Stack
