module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.linear.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem etaleZariskiUnderlying_add (U : Scheme.{0})
    (E : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
      (schemeStack U).toSchPseudofunctor))) (W : U.Opens) :
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U tr.v tr.isEtale
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    let u : (schemeEtaleZariskiModulePresheaf U E).obj (op W) → E.val.obj (op (G.obj W)) :=
      fun x => (uD.hom.app E).hom.app (op (AsSmall.equiv.functor.obj W)) x
    ∀ x y : (schemeEtaleZariskiModulePresheaf U E).obj (op W), u (x + y) = u x + u y := by
  intro tr G uD u x y
  exact etaleZariskiDirectImage_add U E (op (AsSmall.equiv.functor.obj W)) x y

set_option backward.isDefEq.respectTransparency false in
theorem chartSliceUnderlying_add {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (chart : RelativeConeEmbeddingChart p)
    (M : SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over
      (normalSheafChartEtaleObject chart).object))) (W : chart.U.Opens) :
    let Z := normalSheafChartEtaleObject chart
    let E := (normalChartSliceModules hX Z.object).obj M
    let U := chart.U
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U tr.v tr.isEtale
    let B := (sliceChartFunctor hX Z.object).obj (G.obj W)
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    let u : (schemeEtaleZariskiModulePresheaf U E).obj (op W) → M.val.obj (op B) :=
      fun x => (uD.hom.app E).hom.app (op (AsSmall.equiv.functor.obj W)) x
    ∀ x y : (schemeEtaleZariskiModulePresheaf U E).obj (op W), u (x + y) = u x + u y := by
  intro Z E U tr G B uD u x y
  have e := etaleZariskiUnderlying_add U E W
  with_reducible exact e x y

theorem chartFlatEval_add {A B C D : Type 1} {P Q : Type}
    [Add A] [Add B] [Add C] [Add D] [Add P] [Add Q]
    (u : A → B) (t : B → C) (c : C → D) (j : D → ULift.{1} Q)
    (e : ULift.{1} P ≃ A) (n : P → Q)
    (hu : ∀ x y, u (x + y) = u x + u y)
    (ht : ∀ x y, t (x + y) = t x + t y)
    (hc : ∀ x y, c (x + y) = c x + c y)
    (hj : ∀ x y, j (x + y) = j x + j y)
    (hn : ∀ x y, n (x + y) = n x + n y)
    (hi : Function.Injective n)
    (hs : ∀ x, j (c (t (u (e (ULift.up x))))) = ULift.up (n x)) :
    ∀ x y, e (x + y) = e x + e y := by
  rintro ⟨x⟩ ⟨y⟩
  obtain ⟨⟨z⟩, hz⟩ := e.surjective (e ⟨x⟩ + e ⟨y⟩)
  rw [← hz]
  apply congrArg e
  apply ULift.ext
  apply hi
  have hz' := hs z
  rw [hz, hu, ht, hc, hj, hs, hs] at hz'
  exact (hn x y).trans (congrArg ULift.down hz')

theorem chartNativeFlatOpenSection_add {U U' : Scheme.{0}} (h : U' = U) (W : Over U')
    (M : QuasicoherentSheaf U) (V : U.Opens) (o : IsOpenImmersion W.hom)
    (range : HEq W.hom.opensRange V) (x y : M.obj.val.obj (op V)) :
    chartNativeFlatOpenSection h W M V o range (x + y) =
      chartNativeFlatOpenSection h W M V o range x +
        chartNativeFlatOpenSection h W M V o range y := by
  subst U'
  have hV : (⊤ : W.left.Opens) ≤ W.hom ⁻¹ᵁ V := by
    intro t _
    rw [← (eq_of_heq range : W.hom.opensRange = V)]
    exact ⟨t, rfl⟩
  simp only [chartNativeFlatOpenSection_rfl W M V o range _ hV]
  exact map_add (Scheme.Hom.pullbackSectionsLE W.hom M.obj V ⊤ hV) x y

set_option cleanup.letToHave false in
theorem chartFlatSectionEval_add {Base : Scheme.{0}}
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
      ∀ x y, e (x + y) = e x + e y := by
  intro X J R O K Z qb q real vU sameScheme toFlat flat hFlat E chartSite U Y trivialChart
    opensSite opens eps uD down project ev flatEq W B chartW V rel oi hr eval native e hs x y
  have tLin := (chartFlatModuleSection_linear (R.over Z.object) (O.over q)
    vU B V rel flat).1
  let c := eqToIso (congrArg (fun M => M.val.obj (op V)) flatEq)
  let j := (ev.app (sameScheme.symm ▸ N)).app (op V)
  let t := chartFlatModuleSection (R.over Z.object) (O.over q) vU B V rel flat
  let P := N.obj.val.obj (op W)
  let Q := (Scheme.Modules.bigPresheaf (sameScheme.symm ▸ N :
    QuasicoherentSheaf (down.obj q).base.left).obj).obj (op (project.obj V))
  have ha := chartSliceUnderlying_add (S := S) (p := p) hX chart ((Sheaf.moduleDirectImage vU).obj flat) W
  let l : (schemeEtaleZariskiModulePresheaf chart.U E).obj (op W) →
      ((Sheaf.moduleDirectImage vU).obj flat).val.obj (op B) :=
    fun z => (uD.hom.app E).hom.app (op (opens.functor.obj W)) z
  have h := chartFlatEval_add
    (A := (schemeEtaleZariskiModulePresheaf chart.U E).obj (op W))
    (B := ((Sheaf.moduleDirectImage vU).obj flat).val.obj (op B))
    (C := flat.val.obj (op V))
    (D := (real.choose_spec.choose.obj (sameScheme.symm ▸ N)).val.obj (op V))
    (P := P) (Q := Q)
  have hc := map_add c.hom.hom
  have hj := map_add j.hom.hom
  have hn := chartNativeFlatOpenSection_add sameScheme (project.obj V) N W oi hr
  with_reducible have h0 := h l
  with_reducible have h01 := h0 t
  have h02 := h01 (fun x => (eqToHom (congrArg (fun M => M.val.obj (op V)) flatEq)) x)
  have h03 := h02 (fun x => (ev.hom.app (sameScheme.symm ▸ N)).app (op V) x)
  have h04 := h03 e
  let n : P → Q := by
    with_reducible exact chartNativeFlatOpenSection sameScheme (project.obj V) N W oi hr
  with_reducible refine h04 n ?_ ?_ ?_ ?_ ?_ ?_ ?_ x y
  · with_reducible exact ha
  · with_reducible exact tLin
  · exact hc
  · exact hj
  · with_reducible exact hn
  · exact (chartNativeFlatOpenSection_bijective sameScheme (project.obj V) N W oi hr).1
  · exact hs


theorem chartFlatEquiv_add {Base : Scheme.{0}}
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
    ∀ W x y, e W (x + y) = e W x + e W y := by
  exact fun dat sameScheme flat hFlat e he W =>
    let r := he W
    chartFlatSectionEval_add F hF hStk site hX (S := S) (p := p) chart N
      dat.vA sameScheme flat hFlat W r.choose r.choose_spec.choose
      r.choose_spec.choose_spec.choose (e W) r.choose_spec.choose_spec.choose_spec.2

end HodgeAtoms.Stack
