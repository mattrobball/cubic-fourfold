module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartAbsoluteRepresentableMap

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w t s

/-- The comparison map is the adjoint transpose of the transported sheafification-unit section. -/
theorem geometricChartComparison_def
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    {E : Type t} [Category.{s} E] (p : E ⥤ C) (q : E ⥤ D)
    (g : GeometricMorphism J K)
    (d : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (A : E) :
    let U := p.obj A
    let V := q.obj A
    let Uhat := (presheafToSheaf J (Type w)).obj (yoneda.obj U)
    let Vhat := (presheafToSheaf K (Type w)).obj (yoneda.obj V)
    let ηFl := (sheafificationAdjunction K (Type w)).unit.app (yoneda.obj V)
    let ηEtAdj := (sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) (g.R.obj Vhat)
    geometricChartComparison p q g d A =
      (g.adj.homEquiv Uhat Vhat).symm
        (ηEtAdj.symm (yonedaEquiv.symm ((d.inv.app Vhat).app (op A) (ηFl.app (op V) (𝟙 V))))) := by
  intro U V Uhat Vhat ηFl ηEtAdj
  exact (show geometricChartComparison p q g d A =
      chartAbsoluteRepresentableMap p q g d A from rfl).trans
    (chartAbsoluteRepresentableMap_eq p q g d A)

end HodgeAtoms.Stack
