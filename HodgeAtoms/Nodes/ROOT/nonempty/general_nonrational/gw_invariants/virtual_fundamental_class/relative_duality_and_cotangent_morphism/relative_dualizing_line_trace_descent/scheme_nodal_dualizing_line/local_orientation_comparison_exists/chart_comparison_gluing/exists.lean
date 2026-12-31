module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.local_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.local_data_glue

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- The affine determinant comparisons glue to a normalized comparison of determinant lines. -/
@[blueprint "chart_comparison_gluing.exists"]
theorem chartComparisonGluingExists
    {S C : Scheme.{u}} (f : C ⟶ S)
    (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) :
    ∃ θ : (Scheme.Modules.pullback r).obj Line[A] ≅ Line[B],
      IsNormalizedLCIChartComparison r hr θ := by
  obtain ⟨ι, U, hU, φ, _hφeq, hcompat, hnormalized⟩ :=
    chartComparisonLocalDataExists f A B r hr
  obtain ⟨θ, hθ⟩ :=
    chartComparisonLocalDataGlue ((Scheme.Modules.pullback r).obj Line[A]) Line[B] U hU φ hcompat
  exact ⟨θ, hnormalized θ hθ⟩

end HodgeAtoms
