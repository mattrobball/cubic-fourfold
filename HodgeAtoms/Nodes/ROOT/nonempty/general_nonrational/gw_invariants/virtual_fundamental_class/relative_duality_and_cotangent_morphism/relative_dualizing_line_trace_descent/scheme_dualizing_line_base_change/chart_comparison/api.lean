module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry (PrestableFamily)

namespace HodgeAtoms

/-- Unfolding equation for `schemeNodalDualizingLine_chartComparison`. -/
theorem schemeNodalDualizingLine_chartComparison_def
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f')
    (b : (Scheme.Modules.pullback gC).obj
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
      @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf')
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W)
    (hk : k ≫ A.e = A'.e ≫ gC) :
    schemeNodalDualizingLine_chartComparison hf hf' b A A' k hk =
      let L := @schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf
      let α := @schemeNodalDualizingLine_chartIso S S C (𝟙 S) f f (Category.comp_id f) hf A
      let α' := @schemeNodalDualizingLine_chartIso S' S' C' (𝟙 S') f' f'
        (Category.comp_id f') hf' A'
      (Scheme.Modules.pullback k).mapIso α.symm ≪≫
        (Scheme.Modules.pullbackComp k A.e).app L ≪≫
        (Scheme.Modules.pullbackCongr hk).app L ≪≫
        ((Scheme.Modules.pullbackComp A'.e gC).app L).symm ≪≫
        (Scheme.Modules.pullback A'.e).mapIso b ≪≫ α' := by
  rfl

end HodgeAtoms
