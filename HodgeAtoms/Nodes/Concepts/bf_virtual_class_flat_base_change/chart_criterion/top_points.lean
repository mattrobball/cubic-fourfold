module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatModuleModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatModuleModel.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_points_match.of_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.geometric_point
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.top_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the two tautological points along the inverse of the full-open test. -/
theorem chartTopPoints_of_comparison
  {X : SchPseudofunctor.{0}} {D : Type 1} [SmallCategory D]
  {J : GrothendieckTopology (AlgebraicSpaceEtaleObject X)} {K : GrothendieckTopology D}
  (qb : InducedCategory (AlgebraicSpaceEtaleObject X) (fun a : SchemeChartEtaleObjectData X => a.object) ⥤ D) (Z : SchemeChartEtaleObjectData X)
  (B : Over Z.object)
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [(J.over Z.object).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [(K.over (qb.obj Z)).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
  (R : Sheaf J CommRingCat.{1}) (O : Sheaf K CommRingCat.{1})
  (v : Sheaf.RingedToposMorphism R O) (rEt : Sheaf.RingedToposMorphism R (R.over Z.object))
  (rFl : Sheaf.RingedToposMorphism O (O.over (qb.obj Z))) (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over (qb.obj Z)))
  (square : Sheaf.RingedToposMorphism.Iso (rEt.comp vU) (v.comp rFl))
  (eEt : rEt.geometric.L ≅ J.overPullback (Type 1) Z.object)
  (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) (qb.obj Z))
  :
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    ∀ (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
    sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op),
    let q := qb.obj Z
    ∀ (I : Over q → Prop) (H : ∀ V, I V → Prop)
      (native : ∀ (V : Over q) (_rel : vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over q) (Type 1)).obj (yoneda.obj V)), ∀ i : I V, H V i → Prop),
    (∀ (V : Over q) (oi : I V), H V oi → Nonempty (V ≅ Over.mk (𝟙 q))) →
    ∀ (U : Scheme.{0}) (i : B.left.V ≅ AlgSpace.ofScheme.obj U),
    let chartW : SchemeChartEtaleObjectData X := ⟨B.left, U, i⟩
    let V := Over.mk (qb.map (X := chartW) (Y := Z) (InducedCategory.homMk B.hom))
    (∃ (rel : vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over q) (Type 1)).obj (yoneda.obj V)) (oi : I V) (range : H V oi),
    isChartSliceRepresentableComparison Z.object q B V R O v rEt rFl vU square eEt eFl
      (chartAbsoluteRepresentableMap A qb v.geometric d chartW) rel ∧ native V rel oi range) →
    ∃ (V : Over q) (rel : vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over q) (Type 1)).obj (yoneda.obj V)) (oi : I V) (range : H V oi),
    native V rel oi range ∧
    ∃ P : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object))).obj.obj (op q),
      (geometricChartComparison A qb v.geometric d Z).hom.app (op q) P =
        ((sheafificationAdjunction K (Type 1)).unit.app (yoneda.obj q)).app (op q) (𝟙 q) ∧
      ∀ V' : Over q, ∃ (f : V' ⟶ V)
        (pt : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B.left))).obj.obj (op V'.left)),
        (v.geometric.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map B.hom))).hom.app (op V'.left) pt =
          (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object))).obj.map V'.hom.op P ∧
        ChartPointsMatch Z.object q R O v rEt rFl vU square eEt eFl (B := B) (W := V') pt
          ((vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj (yoneda.obj B))).obj.map f.op
            (rel.inv.hom.app (op V) ((toSheafify (K.over q) (yoneda.obj V)).app (op V) (𝟙 V)))) := by
  intro A d q I H native top U i chartW V hm
  obtain ⟨rel, oi, range, hcomp, hn⟩ := hm
  refine ⟨V, rel, oi, range, hn, ?_⟩
  obtain ⟨e⟩ := top V oi range
  have point (T : SchemeChartEtaleObjectData X) :
      ∃ p : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj (A.obj T)))).obj.obj (op (qb.obj T)),
        (geometricChartComparison A qb v.geometric d T).hom.app (op (qb.obj T)) p =
        ((sheafificationAdjunction K (Type 1)).unit.app (yoneda.obj (qb.obj T))).app (op (qb.obj T)) (𝟙 _) := by
    let a := geometricChartComparison A qb v.geometric d T
    let : IsIso a := geometricChartComparison_isIso A qb v.geometric d T
    let x := ((sheafificationAdjunction K (Type 1)).unit.app (yoneda.obj (qb.obj T))).app (op (qb.obj T)) (𝟙 _)
    refine ⟨(inv a).hom.app (op (qb.obj T)) x, ?_⟩
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun l => l.hom) (IsIso.inv_hom_id a)) (op (qb.obj T))) x
  obtain ⟨P,hP⟩ := point Z
  obtain ⟨x,hx⟩ := point chartW
  refine ⟨P,hP,fun V' => ?_⟩
  let f : V' ⟶ V := (Over.homMk V'.hom (Category.comp_id _) : V' ⟶ Over.mk (𝟙 q)) ≫ e.inv
  let pt := (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B.left))).obj.map f.left.op x
  refine ⟨f,pt,?_,?_⟩
  · have h := geometricChartComparison_point_map A qb v.geometric d chartW Z
      (InducedCategory.homMk B.hom) x P hx hP f.left
    let M := v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object))
    exact h.trans (congrArg (fun k : V'.left ⟶ q => M.obj.map k.op P) (Over.w f))
  · let a := geometricChartComparison A qb v.geometric d chartW
    let : IsIso a := geometricChartComparison_isIso A qb v.geometric d chartW
    rw [chartAbsoluteRepresentableMap_eq, ← geometricChartComparison_def A qb v.geometric d chartW] at hcomp
    exact chartPointsMatch_of_isChartSliceRepresentableComparison Z.object q R O v rEt rFl vU
      square eEt eFl (B := B) (W := V) a rel hcomp x hx f

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- On the full open, the native section formula and the two point evaluations
use one comparison and the same map from each test. -/
theorem chartTopPointsMatch {Base : Scheme.{0}}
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
    let W : U.Opens := ⊤
    let B := chartSite.obj (opensSite.obj W)
    ∃ (V : Over q) (rel : vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over q) (Type 1)).obj (yoneda.obj V))
      (openImmersion : IsOpenImmersion (project.obj V).hom)
      (range : HEq (project.obj V).hom.opensRange W),
    (∀ s : N.obj.val.obj (op W),
      let x := (model.hom.app (op W)) (ULift.up s)
      let xs := (uD.hom.app E).hom.app (op (opens.functor.obj W)) x
      let t := chartFlatModuleSection (R.over Z.object) (O.over q) vU B V rel flat xs
      (ev.hom.app (sameScheme.symm ▸ N)).app (op V)
        ((eqToHom (congrArg (fun M => M.val.obj (op V)) flatEq)) t) =
        ULift.up (chartNativeFlatOpenSection sameScheme (project.obj V) N W openImmersion range s)) ∧
    ∃ P : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object))).obj.obj (op q),
      (geometricChartComparison A qb v.geometric d Z).hom.app (op q) P =
        ((sheafificationAdjunction K (Type 1)).unit.app (yoneda.obj q)).app (op q) (𝟙 q) ∧
      ∀ V' : Over q, ∃ (f : V' ⟶ V)
        (pt : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B.left))).obj.obj (op V'.left)),
        (v.geometric.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map B.hom))).hom.app (op V'.left) pt =
          (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object))).obj.map V'.hom.op P ∧
        ChartPointsMatch Z.object q R O v rEt rFl vU square eEt eFl (B := B) (W := V') pt
          ((vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj (yoneda.obj B))).obj.map f.op
            (rel.inv.hom.app (op V) ((toSheafify (K.over q) (yoneda.obj V)).app (op V) (𝟙 V)))) := by
  refine fun v d rEt rFl vU square eEt eFl sameScheme flat hFlat model hmodel => ?_
  let : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  have he := chartTopTestIso F site ((schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj (normalSheafChartEtaleObject chart)) sameScheme
  refine chartTopPoints_of_comparison (schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)) (normalSheafChartEtaleObject chart) ((sliceChartFunctor hX (normalSheafChartEtaleObject chart).object).obj ((zariskiRestrictionSiteFunctor (schemeStack chart.U).toSchPseudofunctor chart.U (((schemeEtaleComparisonFunctor chart.U).obj (Scheme.Etale.mk (𝟙 chart.U))).object).v (((schemeEtaleComparisonFunctor chart.U).obj (Scheme.Etale.mk (𝟙 chart.U))).object).isEtale).obj ⊤))
    _ _ v rEt rFl vU square eEt eFl d _ _ _ he
    ((chart.U.restrictFunctor ⋙ Over.forget chart.U).obj ⊤) (Iso.refl _) ?_
  as_aux_lemma =>
    have hm := Eq.mp (congrArg (fun m => @m Base F hF hStk site hX S p chart N v d rEt rFl vU
      square eEt eFl sameScheme flat hFlat model) isChartFlatModuleModel_eq) hmodel
    exact hm (⊤ : chart.U.Opens)

end HodgeAtoms.Stack
