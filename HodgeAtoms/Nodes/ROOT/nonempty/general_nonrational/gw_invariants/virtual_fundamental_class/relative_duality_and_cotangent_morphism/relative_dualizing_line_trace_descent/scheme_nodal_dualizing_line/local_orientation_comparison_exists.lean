module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The conormal determinant comparisons on common affine presentations glue to a unique
normalized isomorphism of the two local determinant lines. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists"]
theorem local_orientation_comparison_exists
    {S C : Scheme.{u}}
    (f : C ⟶ S) [TauCeti.AlgebraicGeometry.PrestableFamily f]
    (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e) :
    ∃! θ : (Scheme.Modules.pullback r).obj
        (localDeterminantLine A.p A.i A.d A.smooth A.positive A.regular A.conormalRank) ≅
        localDeterminantLine B.p B.i B.d B.smooth B.positive B.regular B.conormalRank,
      IsNormalizedLCIChartComparison r hr θ := by
  exact chart_comparison_gluing f A B r hr

end HodgeAtoms
