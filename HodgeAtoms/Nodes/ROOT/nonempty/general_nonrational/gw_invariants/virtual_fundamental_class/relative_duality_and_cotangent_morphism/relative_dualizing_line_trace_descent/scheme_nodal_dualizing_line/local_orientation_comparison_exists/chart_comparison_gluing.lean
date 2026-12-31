module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.unique

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- The affine determinant comparisons glue on the target chart. On a common affine
refinement, comparison from the source agrees with restriction followed by comparison
from the target, after the canonical identification of successive pullbacks. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing"]
theorem chart_comparison_gluing
    {S C : Scheme.{u}} (f : C ⟶ S)
    (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) :
    ∃! θ : (Scheme.Modules.pullback r).obj Line[A] ≅ Line[B],
      IsNormalizedLCIChartComparison r hr θ := by
  obtain ⟨θ, hθ⟩ := chartComparisonGluingExists f A B r hr
  refine ⟨θ, hθ, ?_⟩
  intro θ' hθ'
  exact (chartComparisonGluingUnique f A B r hr θ θ' hθ hθ').symm

end HodgeAtoms
