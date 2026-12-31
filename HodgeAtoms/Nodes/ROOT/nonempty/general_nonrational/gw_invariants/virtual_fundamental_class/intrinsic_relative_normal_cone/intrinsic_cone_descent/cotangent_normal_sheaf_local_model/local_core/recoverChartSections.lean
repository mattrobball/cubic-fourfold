module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.recoverSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatModuleModel.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_restrict.arrow
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso.api
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.comparison_functor.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The flat module model on the whole chart forces the tautological
sections of the two slice projections to correspond under the chart map. -/
theorem isChartFlatModuleModel.exists_sections {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p)
    (N : QuasicoherentSheaf chart.U) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    let real := flatSlice_vectorModuleRealization F site q
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (rEt : Sheaf.RingedToposMorphism R (R.over Z.object))
      (rFl : Sheaf.RingedToposMorphism O (O.over q))
      (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over q))
      (square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl))
      (eEt : rEt.geometric.L ≅ J.overPullback (Type 1) Z.object)
      (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) q)
      (sameScheme : (AsSmall.down.obj q).base.left = chart.U),
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ real.choose_spec.choose
    ∀ (flat : SheafOfModules.{1} (ringCatSheaf (O.over q))), ∀ (hFlat : flat = toFlat.obj N),
    let E := (normalChartSliceModules hX Z.object).obj ((Sheaf.moduleDirectImage.{1} vU).obj flat)
    ∀ (model : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf chart.U E),
    isChartFlatModuleModel F hF hStk site hX chart N v d rEt rFl vU square eEt eFl sameScheme
      flat hFlat model →
    let chartMap := geometricChartComparison A qb v.geometric d Z
    ∃ (tEt : ⊤_ (Sheaf (J.over Z.object) (Type 1)) ⟶
        rEt.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object)))
      (tFl : ⊤_ (Sheaf (K.over q) (Type 1)) ⟶
        rFl.geometric.L.obj ((presheafToSheaf K (Type 1)).obj (yoneda.obj q))),
      (∀ (B : Over Z.object) x,
        ((tEt ≫ eEt.hom.app ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type 1)).unit.app (yoneda.obj Z.object)).app (op B.left) B.hom) ∧
      (∀ (B : Over q) x,
        ((tFl ≫ eFl.hom.app ((presheafToSheaf K (Type 1)).obj (yoneda.obj q))).hom.app (op B)) x =
        ((sheafificationAdjunction K (Type 1)).unit.app (yoneda.obj q)).app (op B.left) B.hom) ∧
      vU.geometric.L.map tEt ≫
        square.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object)) ≫
        rFl.geometric.L.map chartMap = terminal.from _ ≫ tFl := by
  intro X J R O K Z qb q A real v d rEt rFl vU square eEt eFl sameScheme toFlat flat hFlat E model hmodel chartMap
  let chartSite := sliceChartFunctor hX Z.object
  let U := chart.U
  let Y := (schemeStack U).toSchPseudofunctor
  let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
  let opensSite := zariskiRestrictionSiteFunctor Y U trivialChart.v trivialChart.isEtale
  let W : U.Opens := ⊤
  let B := chartSite.obj (opensSite.obj W)
  let chartW : SchemeChartEtaleObjectData X :=
    ⟨B.left, (U.restrictFunctor ⋙ Over.forget U).obj W, Iso.refl _⟩
  let k := InducedCategory.homMk (F := SchemeChartEtaleObjectData.object) (X := chartW) (Y := Z) B.hom
  let V : Over q := Over.mk (qb.map k)
  have hiφ : IsIso (EtaleSiteHom.φ B.hom) := by
    have he : EtaleSiteHom.φ B.hom = AlgSpace.ofScheme.map W.ι := by
      apply InducedCategory.hom_ext
      ext T x
      rfl
    rw [he]
    change IsIso (AlgSpace.ofScheme.map (⊤ : U.Opens).ι)
    exact (AlgSpace.ofScheme.mapIso U.topIso).isIso_hom
  have hi := etaleSiteHom_isIso_of_underlying_isIso B.hom
  rw [isChartFlatModuleModel_eq] at hmodel
  refine (hmodel W).elim fun rel h => h.elim fun _ h => h.elim fun _ h => ?_
  have hr := h.1
  have hn := chartAbsoluteRepresentableMap_natural A qb v.geometric d k
  rw [chartAbsoluteRepresentableMap_eq A qb v.geometric d Z,
    ← geometricChartComparison_def A qb v.geometric d Z] at hn
  exact chartSliceSection_of_representable (U := Z.object) (V := q) (chartMap := chartMap) rEt rFl vU square eEt eFl B V hi
    (chartAbsoluteRepresentableMap A qb v.geometric d chartW) hn rel hr

end HodgeAtoms.Stack
