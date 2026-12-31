module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.top_points

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
@[blueprint "HodgeAtoms.Stack.markedChartPointExtraction"]
theorem markedChartPointExtraction {Base : Scheme.{0}}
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
    ∀ (flat : SheafOfModules.{1} (ringCatSheaf (O.over q))) (hFlat : flat = toFlat.obj N),
    let E := (normalChartSliceModules hX Z.object).obj ((Sheaf.moduleDirectImage.{1} vU).obj flat)
    ∀ (model : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf chart.U E),
    isChartFlatModuleModel F hF hStk site hX chart N v d rEt rFl vU square eEt eFl sameScheme flat hFlat model →
    ∃ B : Over Z.object,
    ∃ P : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object))).obj.obj (op q),
      (geometricChartComparison A qb v.geometric d Z).hom.app (op q) P =
        ((sheafificationAdjunction K (Type 1)).unit.app (yoneda.obj q)).app (op q) (𝟙 q) ∧
      ∀ V' : Over q, ∃
        (pt : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B.left))).obj.obj (op V'.left))
        (y : (vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj (yoneda.obj B))).obj.obj (op V')),
        (v.geometric.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map B.hom))).hom.app (op V'.left) pt =
          (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object))).obj.map V'.hom.op P ∧
        ChartPointsMatch Z.object q R O v rEt rFl vU square eEt eFl (B := B) (W := V') pt y := by
  refine fun v d rEt rFl vU square eEt eFl sameScheme flat hFlat model hmodel => ?_
  obtain ⟨V, rel, _, _, _, P, hP, tests⟩ :=
    chartTopPointsMatch F hF hStk site hX chart N v d rEt rFl vU square eEt eFl sameScheme
      flat hFlat model hmodel
  let Z := normalSheafChartEtaleObject chart
  let chartSite := sliceChartFunctor hX Z.object
  let U := chart.U
  let Y := (schemeStack U).toSchPseudofunctor
  let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
  let opensSite := zariskiRestrictionSiteFunctor Y U trivialChart.v trivialChart.isEtale
  let W : U.Opens := ⊤
  let B := chartSite.obj (opensSite.obj W)
  refine ⟨B, P, hP, fun W => ?_⟩
  obtain ⟨f, pt, hpt, matchPt⟩ := tests W
  exact ⟨pt, _, hpt, matchPt⟩

end HodgeAtoms.Stack
