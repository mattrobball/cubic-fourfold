module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat.base_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatModuleModel
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The represented flat test associated to an open has exactly that open as image. -/
theorem chartFlatOpenTest {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let chartSite := sliceChartFunctor hX Z.object
    let U := chart.U
    let Y := (schemeStack U).toSchPseudofunctor
    let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opensSite := zariskiRestrictionSiteFunctor Y U trivialChart.v trivialChart.isEtale
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let project := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    ∀ W : U.Opens,
    let B := chartSite.obj (opensSite.obj W)
    let chartW : SchemeChartEtaleObjectData X :=
      ⟨B.left, (U.restrictFunctor ⋙ Over.forget U).obj W, Iso.refl _⟩
    let V : Over q := Over.mk (qb.map (X := chartW) (Y := Z) (InducedCategory.homMk B.hom))
    ∃ h : IsOpenImmersion (project.obj V).hom,
      HEq (project.obj V).hom.opensRange W := by
  have transport {A B U : Scheme.{0}} (W : U.Opens) (f : A ⟶ B)
      (ha : A = W.toScheme) (hb : B = U)
      (hf : f = eqToHom ha ≫ W.ι ≫ eqToHom hb.symm) :
      ∃ h : IsOpenImmersion f, HEq f.opensRange W := by
    subst A B
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
    subst f
    exact ⟨inferInstance, heq_of_eq W.opensRange_ι⟩
  intro X Z qb q chartSite U Y trivialChart opensSite down project W B chartW V
  obtain ⟨e, he⟩ := schemeChartToBigFlat_base_map F
  refine transport W (project.obj V).hom (e chartW) (e Z) ?_
  let k := InducedCategory.homMk (F := SchemeChartEtaleObjectData.object)
    (X := chartW) (Y := Z) B.hom
  refine (he k).trans ?_
  have hφ : B.hom.φ = AlgSpace.ofScheme.map W.ι := by
    ext T x
    change (x ≫ W.ι) ≫ 𝟙 U = x ≫ W.ι
    exact Category.comp_id _
  change _ ≫ AlgSpace.ofScheme.preimage (𝟙 _ ≫ B.hom.φ ≫ 𝟙 _) ≫ _ = _
  rw [Category.id_comp, Category.comp_id, hφ, Functor.preimage_map]

end HodgeAtoms.Stack
