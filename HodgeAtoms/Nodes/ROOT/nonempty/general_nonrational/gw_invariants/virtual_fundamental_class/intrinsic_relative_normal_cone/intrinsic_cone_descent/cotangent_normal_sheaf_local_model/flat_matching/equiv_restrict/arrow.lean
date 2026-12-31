module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartAbsoluteRepresentableMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_beta

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The absolute comparison of representable tests is natural in the test. -/
theorem chartAbsoluteRepresentableMap_natural
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type 1)] [HasWeakSheafify K (Type 1)]
    {E : Type 1} [SmallCategory E] (p : E ⥤ C) (q : E ⥤ D) (v : GeometricMorphism J K)
    (d : v.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    {A W : E} (k : A ⟶ W) :
    v.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map (p.map k))) ≫
        chartAbsoluteRepresentableMap p q v d W =
      chartAbsoluteRepresentableMap p q v d A ≫
        (presheafToSheaf K (Type 1)).map (yoneda.map (q.map k)) := by
  rw [chartAbsoluteRepresentableMap_eq p q v d W, ← geometricChartComparison_def p q v d W,
    chartAbsoluteRepresentableMap_eq p q v d A, ← geometricChartComparison_def p q v d A]
  exact geometricChartComparison_natural p q v d A W k

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- An inclusion of opens of the chart gives a map of flat tests compatible with the absolute
comparisons of étale and flat tests. -/
theorem chartFlatEtaleArrow_restrict {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    let v : Sheaf.RingedToposMorphism R O := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op :=
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
    ∀ {W W' : chart.U.Opens} (i : W' ⟶ W),
    let chartSite := sliceChartFunctor hX Z.object
    let U := chart.U
    let Y := (schemeStack U).toSchPseudofunctor
    let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opensSite := zariskiRestrictionSiteFunctor Y U trivialChart.v trivialChart.isEtale
    let B := chartSite.obj (opensSite.obj W)
    let B' := chartSite.obj (opensSite.obj W')
    let chartW : SchemeChartEtaleObjectData X :=
      ⟨B.left, (U.restrictFunctor ⋙ Over.forget U).obj W, Iso.refl _⟩
    let chartW' : SchemeChartEtaleObjectData X :=
      ⟨B'.left, (U.restrictFunctor ⋙ Over.forget U).obj W', Iso.refl _⟩
    let V : Over q := Over.mk (qb.map (X := chartW) (Y := Z) (InducedCategory.homMk B.hom))
    let V' : Over q := Over.mk (qb.map (X := chartW') (Y := Z) (InducedCategory.homMk B'.hom))
    let g : B' ⟶ B := chartSite.map (opensSite.map i)
    ∃ f : V' ⟶ V, f.left = qb.map (X := chartW') (Y := chartW) (InducedCategory.homMk g.left) ∧
      v.geometric.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map g.left)) ≫
          chartAbsoluteRepresentableMap A qb v.geometric d chartW =
        chartAbsoluteRepresentableMap A qb v.geometric d chartW' ≫
          (presheafToSheaf K (Type 1)).map (yoneda.map f.left) := by
  intro X J R O K Z qb q A v d W W' i chartSite U Y trivialChart opensSite B B' chartW chartW' V V' g
  refine ⟨Over.homMk (qb.map (InducedCategory.homMk (F := SchemeChartEtaleObjectData.object)
    (X := chartW') (Y := chartW) g.left)) ?_, rfl, ?_⟩
  · exact (qb.map_comp (InducedCategory.homMk (F := SchemeChartEtaleObjectData.object)
        (X := chartW') (Y := chartW) g.left)
      (InducedCategory.homMk (F := SchemeChartEtaleObjectData.object)
        (X := chartW) (Y := Z) B.hom)).symm.trans
      (congrArg qb.map (InducedCategory.hom_ext
        (f := InducedCategory.homMk (F := SchemeChartEtaleObjectData.object)
          (X := chartW') (Y := chartW) g.left ≫
          InducedCategory.homMk (F := SchemeChartEtaleObjectData.object)
            (X := chartW) (Y := Z) B.hom)
        (g := InducedCategory.homMk (F := SchemeChartEtaleObjectData.object)
          (X := chartW') (Y := Z) B'.hom) g.w))
  · exact chartAbsoluteRepresentableMap_natural A qb v.geometric d
      (InducedCategory.homMk (F := SchemeChartEtaleObjectData.object) (X := chartW')
        (Y := chartW) g.left)

end HodgeAtoms.Stack
