module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.linear.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_smul.steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_smul.scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_smul.value

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
/-- A bijection of lifted sections on an open of the chart preserves multiplication by a
function once evaluation on a flat test is native pullback and the scalar obtained on the test
acts on native pullbacks as the function does. -/
theorem chartFlatSectionEval_smul {Base : Scheme.{0}}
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
    let real := flatSlice_vectorModuleRealization F site q
    ∀ (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over q))
      (sameScheme : (AsSmall.down.obj q).base.left = chart.U),
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ real.choose_spec.choose
    ∀ (flat : SheafOfModules.{1} (ringCatSheaf (O.over q))) (hFlat : flat = toFlat.obj N),
    let E := (normalChartSliceModules hX Z.object).obj ((Sheaf.moduleDirectImage.{1} vU).obj flat)
    let chartSite := sliceChartFunctor hX Z.object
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
    ∀ (rel : vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over q) (Type 1)).obj (yoneda.obj V))
      (openImmersion : IsOpenImmersion (project.obj V).hom)
      (range : HEq (project.obj V).hom.opensRange W),
    let eval := fun x : (schemeEtaleZariskiModulePresheaf chart.U E).obj (op W) =>
      let xs := (uD.hom.app E).hom.app (op (opens.functor.obj W)) x
      let t := chartFlatModuleSection (R.over Z.object) (O.over q) vU B V rel flat xs
      (ev.hom.app (sameScheme.symm ▸ N)).app (op V)
        ((eqToHom (congrArg (fun M => M.val.obj (op V)) flatEq)) t)
    let native := chartNativeFlatOpenSection sameScheme (project.obj V) N W openImmersion range
    ∀ e : ULift.{1} (N.obj.val.obj (op W)) ≃
        (schemeEtaleZariskiModulePresheaf chart.U E).obj (op W),
      (∀ s, eval (e (ULift.up s)) = ULift.up (native s)) →
      ∀ a : chart.U.ringCatSheaf.obj.obj (op W),
      let gFunc : globalFunctions (opensSite.obj W).V.obj :=
        (representedGlobalSectionsEvaluation (AlgebraicGeometry.Scheme.Opens.toScheme W)).symm
          (U.restrictFunctorΓ.inv.app (op W) a)
      let b : (ringCatSheaf (R.over Z.object)).obj.obj (op B) :=
        (toSheafify J (structurePresheaf X)).app (op B.left) gFunc
      let pt := rel.inv.hom.app (op V) ((toSheafify (K.over q) (yoneda.obj V)).app (op V) (𝟙 V))
      let r : (ringCatSheaf (O.over q)).obj.obj (op V) :=
        cotangentPulledBackRingSections vU.geometric vU.structureMap pt b
      (∀ s, (show (Scheme.bigRingCatSheaf (down.obj q).base.left).obj.obj (op (project.obj V)) from
        (real.choose.hom.app (op V) r).down) • native s = native (a • s)) →
      ∀ s : N.obj.val.obj (op W), e (ULift.up (a • s)) = a • e (ULift.up s) := by
  intro X J R O K Z qb q real vU sameScheme toFlat flat hFlat E chartSite U Y trivialChart
    opensSite opens eps uD down project ev flatEq W B chartW V rel oi hr eval native e hs
    a gFunc b pt r hn
  have tLin := (chartFlatModuleSection_linear (R.over Z.object) (O.over q)
    vU B V rel flat).2 b
  let c := eqToIso (congrArg (fun M => M.val.obj (op V)) flatEq)
  let t := chartFlatModuleSection (R.over Z.object) (O.over q) vU B V rel flat
  let P := N.obj.val.obj (op W)
  let Q := (Scheme.Modules.bigPresheaf (sameScheme.symm ▸ N :
    QuasicoherentSheaf (down.obj q).base.left).obj).obj (op (project.obj V))
  have ha := chartSliceUnderlying_smul (S := S) (p := p) hX chart
    ((Sheaf.moduleDirectImage vU).obj flat) W a
  let l : (schemeEtaleZariskiModulePresheaf chart.U E).obj (op W) →
      ((Sheaf.moduleDirectImage vU).obj flat).val.obj (op B) :=
    fun z => (uD.hom.app E).hom.app (op (opens.functor.obj W)) z
  have hc := map_smul c.hom.hom r
  have hj := real.choose_spec.choose_spec.2.choose_spec (sameScheme.symm ▸ N) (op V) r
  let n : P → Q := by
    with_reducible exact chartNativeFlatOpenSection sameScheme (project.obj V) N W oi hr
  have h := chartFlatEval_intertwine
    (A := (schemeEtaleZariskiModulePresheaf chart.U E).obj (op W))
    (B := ((Sheaf.moduleDirectImage vU).obj flat).val.obj (op B))
    (C := flat.val.obj (op V))
    (D := (real.choose_spec.choose.obj (sameScheme.symm ▸ N)).val.obj (op V))
    (P := P) (Q := Q)
  with_reducible have h0 := h l
  with_reducible have h01 := h0 t
  have h02 := h01 (fun x => (eqToHom (congrArg (fun M => M.val.obj (op V)) flatEq)) x)
  have h03 := h02 (fun x => (ev.hom.app (sameScheme.symm ▸ N)).app (op V) x)
  have h04 := h03 e n (fun x => a • x) (fun x => b • x) (fun x => r • x) (fun x => r • x)
    (fun x => a • x)
    (fun x => (show (Scheme.bigRingCatSheaf (down.obj q).base.left).obj.obj
      (op (project.obj V)) from (real.choose.hom.app (op V) r).down) • x)
  refine h04 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · with_reducible exact ha
  · with_reducible exact tLin
  · exact hc
  · exact hj
  · exact hn
  · exact (chartNativeFlatOpenSection_bijective sameScheme (project.obj V) N W oi hr).1
  · exact hs

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartFlatEquiv_smul {Base : Scheme.{0}}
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
    ∀ W (a : chart.U.ringCatSheaf.obj.obj (op W)) x, e W (a • x) = a • e W x := by
  refine fun dat sameScheme flat hFlat e he W a x => ?_
  refine (he W).elim fun rel h₁ => h₁.elim fun oi h₂ => h₂.elim fun hr h₃ => ?_
  refine (chartFlatOpen_base F hF hStk hX chart sameScheme W).elim fun hBase hHom => ?_
  have hr' := chartFlatOpenScalar_value F hF hStk site hX chart dat W rel h₃.1 a hBase
  have h := chartFlatSectionEval_smul F hF hStk site hX chart N dat.vA sameScheme flat hFlat W
    rel oi hr (e W) h₃.2 a
  refine h (fun s => ?_) x.down
  refine Eq.trans ?_ (chartNativeFlatOpenSection_smul sameScheme _ N W oi hr hBase hHom a s)
  exact congrArg (fun z : (Scheme.bigRingCatSheaf _).obj.obj (op _) =>
    z • chartNativeFlatOpenSection sameScheme _ N W oi hr s) hr'

end HodgeAtoms.Stack
