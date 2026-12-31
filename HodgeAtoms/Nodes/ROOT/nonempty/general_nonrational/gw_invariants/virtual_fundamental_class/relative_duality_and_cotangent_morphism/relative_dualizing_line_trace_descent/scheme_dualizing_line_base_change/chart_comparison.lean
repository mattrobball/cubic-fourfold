module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry (PrestableFamily)

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- Given a comparison isomorphism `b : (gC)^* ω_f ≅ ω_{f'}` between the relative nodal dualizing
lines of two prestable families `f : C ⟶ S` and `f' : C' ⟶ S'`, and étale lci charts `A` of `f`
and `A'` of `f'` with a chart map `k : A'.W ⟶ A.W` satisfying `k ≫ A.e = A'.e ≫ gC`, the induced
chart comparison `k^* Line[A] ≅ Line[A']` obtained by conjugating the pullback of `b` along `A'.e`
by the chart isomorphisms of `A` and `A'` and the canonical pullback comparison isomorphisms. -/
@[blueprint "dualizing_line_chart_comparison"]
noncomputable def schemeNodalDualizingLine_chartComparison
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f')
    (b : (Scheme.Modules.pullback gC).obj
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
      @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf')
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W)
    (hk : k ≫ A.e = A'.e ≫ gC) :
    (Scheme.Modules.pullback k).obj Line[A] ≅ Line[A'] :=
  let L := @schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf
  let α := @schemeNodalDualizingLine_chartIso S S C (𝟙 S) f f (Category.comp_id f) hf A
  let α' := @schemeNodalDualizingLine_chartIso S' S' C' (𝟙 S') f' f'
    (Category.comp_id f') hf' A'
  (Scheme.Modules.pullback k).mapIso α.symm ≪≫
    (Scheme.Modules.pullbackComp k A.e).app L ≪≫
    (Scheme.Modules.pullbackCongr hk).app L ≪≫
    ((Scheme.Modules.pullbackComp A'.e gC).app L).symm ≪≫
    (Scheme.Modules.pullback A'.e).mapIso b ≪≫ α'

end HodgeAtoms
