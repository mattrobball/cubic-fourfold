module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.point_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_restrict.steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_restrict.arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_restrict.sites

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartFlatEquiv_restrict {Base : Scheme.{0}}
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
    let v : Sheaf.RingedToposMorphism R O := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op :=
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
    ∀ (dat : ChartSliceData R O v Z.object q (geometricChartComparison A qb v.geometric d Z)),
    let vU := dat.vA
    ∀ (sameScheme : (AsSmall.down.obj q).base.left = chart.U),
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ real.choose_spec.choose
    ∀ (flat : SheafOfModules.{1} (ringCatSheaf (O.over q))) (hFlat : flat = toFlat.obj N),
    let E := (normalChartSliceModules hX Z.object).obj ((Sheaf.moduleDirectImage.{1} vU).obj flat)
    ∀ (e : ∀ W : chart.U.Opens, ULift.{1} (N.obj.val.obj (op W)) ≃
        (schemeEtaleZariskiModulePresheaf chart.U E).obj (op W)),
    (let chartSite := sliceChartFunctor hX Z.object
    let U := chart.U
    let Y := (schemeStack U).toSchPseudofunctor
    let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opensSite := zariskiRestrictionSiteFunctor Y U trivialChart.v trivialChart.isEtale
    let opens : U.Opens ≌ AsSmall.{1} U.Opens := AsSmall.equiv
    let eps := etaleZariskiRingedToposMorphism U
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let project := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    let ev := real.choose_spec.choose_spec.2.choose
    let flatEq : flat = real.choose_spec.choose.obj (sameScheme.symm ▸ N) :=
      hFlat.trans (chartTransportModuleObj sameScheme real.choose_spec.choose N)
    ∀ W : U.Opens,
    let B := chartSite.obj (opensSite.obj W)
    let chartW : SchemeChartEtaleObjectData X :=
      ⟨B.left, (U.restrictFunctor ⋙ Over.forget U).obj W, Iso.refl _⟩
    let V : Over q := Over.mk (qb.map (X := chartW) (Y := Z) (InducedCategory.homMk B.hom))
    ∃ (rel : vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over q) (Type 1)).obj (yoneda.obj V))
      (openImmersion : IsOpenImmersion (project.obj V).hom)
      (range : HEq (project.obj V).hom.opensRange W),
    isChartSliceRepresentableComparison Z.object q B V R O v dat.rEt dat.rFl vU dat.square
      dat.eEt dat.eFl (chartAbsoluteRepresentableMap A qb v.geometric d chartW) rel ∧
    let eval := fun x : (schemeEtaleZariskiModulePresheaf chart.U E).obj (op W) =>
      let xs := (uD.hom.app E).hom.app (op (opens.functor.obj W)) x
      let t := chartFlatModuleSection (R.over Z.object) (O.over q) vU B V rel flat xs
      (ev.hom.app (sameScheme.symm ▸ N)).app (op V)
        ((eqToHom (congrArg (fun M => M.val.obj (op V)) flatEq)) t)
    let native := chartNativeFlatOpenSection sameScheme (project.obj V) N W openImmersion range
    ∀ s, eval (e W (ULift.up s)) = ULift.up (native s)) →
    ∀ {W W' : chart.U.Opens} (i : W' ⟶ W) x,
      e W' ((uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.obj.val).map i.op x) =
        (schemeEtaleZariskiModulePresheaf chart.U E).map i.op (e W x) := by
  refine fun dat sameScheme flat hFlat e he {W W'} i (x : ULift.{1} (N.obj.val.obj (op W))) => ?_
  obtain ⟨s⟩ := x
  change e W' (ULift.up (N.obj.val.map i.op s)) = _
  refine (he W).elim fun rel h₁ => h₁.elim fun oi h₂ => h₂.elim fun hr h₃ => ?_
  refine (he W').elim fun rel' h₁' => h₁'.elim fun oi' h₂' => h₂'.elim fun hr' h₃' => ?_
  refine (chartFlatEtaleArrow_restrict F hF hStk site hX chart i).elim fun f hf => ?_
  have hpt := chartSliceComparison_natural _ f h₃.1 h₃'.1 hf.2 _ dat.hTautFl
  have k₀ := chartFlatEval_restrict_of_sites _ _ dat.vA _ f rel rel' hpt sameScheme
    (Over.post (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙ Over.iteratedSliceForward
        (AsSmall.down.obj ((schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤
          AsSmall.{1} F.CoGrothendieck)).obj (normalSheafChartEtaleObject chart))).base)
    N flat _ (hFlat.trans (chartTransportModuleObj sameScheme _ N)) i oi oi' hr hr'
    ((fun (V : Over ((schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
        (normalSheafChartEtaleObject chart)))
      (z : ((flatSlice_vectorModuleRealization F site
      ((schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
        (normalSheafChartEtaleObject chart))).choose_spec.choose.obj
        (sameScheme.symm ▸ N)).val.obj (op V)) =>
      ((flatSlice_vectorModuleRealization F site
      ((schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
        (normalSheafChartEtaleObject chart))).choose_spec.choose_spec.2.choose.hom.app
        (sameScheme.symm ▸ N)).app (op V) z) _)
    ((fun (V : Over ((schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
        (normalSheafChartEtaleObject chart)))
      (z : ((flatSlice_vectorModuleRealization F site
      ((schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
        (normalSheafChartEtaleObject chart))).choose_spec.choose.obj
        (sameScheme.symm ▸ N)).val.obj (op V)) =>
      ((flatSlice_vectorModuleRealization F site
      ((schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
        (normalSheafChartEtaleObject chart))).choose_spec.choose_spec.2.choose.hom.app
        (sameScheme.symm ▸ N)).app (op V) z) _)
  have k := k₀ (@ULift.up.{1, 0} _) (fun y => ULift.down y) (@ULift.up.{1, 0} _) (fun y => ULift.down y)
    (fun _ => rfl) (fun _ => rfl)
    (flatSliceEval_restrict F hF site _ (sameScheme.symm ▸ N) f)
    (schemeEtaleZariskiModulePresheaf chart.U ((normalChartSliceModules hX (normalSheafChartEtaleObject chart).object).obj
        ((Sheaf.moduleDirectImage dat.vA).obj flat)))
    (fun x => ((eqToIso (Sheaf.moduleDirectImage_comp_underlying
      (etaleZariskiRingedToposMorphism chart.U))).hom.app
        ((normalChartSliceModules hX (normalSheafChartEtaleObject chart).object).obj
        ((Sheaf.moduleDirectImage dat.vA).obj flat))).hom.app
        (op (AsSmall.equiv.functor.obj W)) x)
    (fun x => ((eqToIso (Sheaf.moduleDirectImage_comp_underlying
      (etaleZariskiRingedToposMorphism chart.U))).hom.app
        ((normalChartSliceModules hX (normalSheafChartEtaleObject chart).object).obj
        ((Sheaf.moduleDirectImage dat.vA).obj flat))).hom.app
        (op (AsSmall.equiv.functor.obj W')) x)
  have hu := chartSliceUnderlying_restrict (S := S) (p := p) hX chart
    ((Sheaf.moduleDirectImage dat.vA).obj flat) i
  set_option backward.isDefEq.respectTransparency true in
  have k₁ := k (by with_reducible exact hu) (by with_reducible exact e W)
    (by with_reducible exact e W')
  set_option backward.isDefEq.respectTransparency true in
  have k₂ := k₁ (by with_reducible exact h₃.2) (by with_reducible exact h₃'.2) s
  set_option backward.isDefEq.respectTransparency true in
  with_reducible exact k₂

end HodgeAtoms.Stack
