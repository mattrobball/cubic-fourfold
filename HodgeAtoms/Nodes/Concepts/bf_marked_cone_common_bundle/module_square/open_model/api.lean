module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.top_points

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatModuleModel
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The normalized chart model represents each native section on a flat open test. -/
theorem markedOpenSectionModel {Base : Scheme.{0}}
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
    let Y := (schemeStack chart.U).toSchPseudofunctor
    let tr := ((schemeEtaleComparisonFunctor chart.U).obj (Scheme.Etale.mk (𝟙 chart.U))).object
    let opens := zariskiRestrictionSiteFunctor Y chart.U tr.v tr.isEtale
    let P := Over.post (X := q) (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙ Over.iteratedSliceForward (AsSmall.down.obj q).base
    ∀ (W : chart.U.Opens) (s : N.obj.val.obj (op W)),
    let B := (sliceChartFunctor hX Z.object).obj (opens.obj W)
    let x := model.hom.app (op W) (ULift.up s)
    let eq := hFlat.trans (chartTransportModuleObj sameScheme real.choose_spec.choose N)
    ∃ (V : Over q) (rel : vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj
        (yoneda.obj B)) ≅ (presheafToSheaf (K.over q) (Type 1)).obj (yoneda.obj V))
      (o : IsOpenImmersion (P.obj V).hom) (ho : HEq (P.obj V).hom.opensRange W),
      let t := chartFlatModuleSection (R.over Z.object) (O.over q) vU B V rel flat x
      (real.choose_spec.choose_spec.2.choose.hom.app (sameScheme.symm ▸ N)).app (op V)
        ((eqToHom (congrArg (fun M => M.val.obj (op V)) eq)) t) =
        ULift.up (chartNativeFlatOpenSection sameScheme (P.obj V) N W o ho s) := by
  intro X J R O K Z qb q A real v d rEt rFl vU square eEt eFl sameScheme toFlat flat hFlat E model
    hmodel Y tr opens P W s B x eq
  unfold isChartFlatModuleModel at hmodel
  obtain ⟨rel,o,ho,_,hs⟩ := hmodel W
  exact ⟨_,rel,o,ho, hs s⟩

end HodgeAtoms.Stack
