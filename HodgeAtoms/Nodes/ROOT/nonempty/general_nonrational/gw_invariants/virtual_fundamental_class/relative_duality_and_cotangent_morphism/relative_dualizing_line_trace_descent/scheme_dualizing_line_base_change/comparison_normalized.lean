module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (PrestableFamily)

namespace HodgeAtoms

/-- A comparison isomorphism `b : (gC)^* ω_f ≅ ω_{f'}` between the relative nodal dualizing
lines of two prestable families `f : C ⟶ S` and `f' : C' ⟶ S'` is normalized over `g : S' ⟶ S`
and `gC : C' ⟶ C`, for the Cartesian square formed by `gC`, `f'`, `f` and `g`, if for every
pair of étale lci charts `A` of `f` and `A'` of `f'` of equal ambient relative dimension
related by Cartesian squares on the chart spaces, smooth ambient schemes, and closed
immersions, the induced chart comparison satisfies `IsNormalizedLCIBaseChange`. -/
@[blueprint "dualizing_line_comparison_normalized"]
def IsNormalizedDualizingLineComparison
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
    (g : S' ⟶ S) (gC : C' ⟶ C) (_hsq : IsPullback gC f' f g)
    (hf : PrestableFamily f) (hf' : PrestableFamily f')
    (b : (Scheme.Modules.pullback gC).obj
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
      @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf') : Prop :=
  ∀ (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (hd : A.d = A'.d) (he : IsPullback k A'.e A.e gC), IsPullback l A'.p A.p g →
      IsPullback k A'.i A.i l →
      IsNormalizedLCIBaseChange g k l hd
        (schemeNodalDualizingLine_chartComparison hf hf' b A A' k he.w)

end HodgeAtoms
