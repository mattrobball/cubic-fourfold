module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.comparison_normalized
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.comparison_normalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (PrestableFamily)

namespace HodgeAtoms

/-- Public chartwise criterion for a normalized comparison. The base-change coherence theorem
uses this API in both directions to obtain the chartwise normalization condition and to package it
back into `IsNormalizedDualizingLineComparison`, without unfolding that predicate at the call site. -/
theorem isNormalizedDualizingLineComparison_iff
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
    (g : S' ⟶ S) (gC : C' ⟶ C) (hsq : IsPullback gC f' f g)
    (hf : PrestableFamily f) (hf' : PrestableFamily f')
    (b : (Scheme.Modules.pullback gC).obj
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
      @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf') :
    IsNormalizedDualizingLineComparison g gC hsq hf hf' b ↔
      ∀ (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
        (hd : A.d = A'.d) (he : IsPullback k A'.e A.e gC), IsPullback l A'.p A.p g →
          IsPullback k A'.i A.i l →
          IsNormalizedLCIBaseChange g k l hd
            (schemeNodalDualizingLine_chartComparison hf hf' b A A' k he.w) := by
  rfl

end HodgeAtoms
