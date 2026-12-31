module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.top_points
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.evaluated_section

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.top_scalar
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.iso_coefficient
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.conormal_coefficient
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

/-- If two sections of the module direct image agree, their dual evaluations
of the corresponding direct-image sections agree. -/
theorem evaluateDirectImageSection_dual_congr {C D : Type w} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (v : Sheaf.RingedToposMorphism R S)
    {M : SheafOfModules.{w} (ringCatSheaf S)} {B : C} {W : D}
    (t : (v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B))).obj.obj
      (op W))
    (ξ : (SheafOfModules.dual M).val.obj (op W))
    {x y : ((Sheaf.moduleDirectImage v).obj M).val.obj (op B)} (h : x = y) :
    evaluateSheafDualSection S M W
      (evaluateDirectImageSection
        (F := ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj M))
        v.geometric t x) ξ =
    evaluateSheafDualSection S M W
      (evaluateDirectImageSection
        (F := ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj M))
        v.geometric t y) ξ := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
attribute [local irreducible] Sheaf.modulePullback
/-- On the matching tests over the top open, applying a frame coefficient of the
projected cochain map to a dual cone point recovers the corresponding function. -/
theorem chartFrameCoefficient_normalCone {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p)
    (Y₀ : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor))) :
    letI := chart.isClosedImmersion
    let N := chart.i.conormal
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
    letI := TauCeti.SheafOfModules.monoidalClosed (O.over q)
    let E := (normalChartSliceModules hX Z.object).obj
      ((Sheaf.moduleDirectImage.{1} vU).obj (toFlat.obj N))
    ∀ (model : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf chart.U E),
    isChartFlatModuleModel F hF hStk site hX chart N v d rEt rFl vU square eEt eFl sameScheme
      (toFlat.obj N) rfl model →
    let chartSite := sliceChartFunctor hX Z.object
    let U := chart.U
    let Y := (schemeStack U).toSchPseudofunctor
    let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opensSite := zariskiRestrictionSiteFunctor Y U trivialChart.v trivialChart.isEtale
    let opens : U.Opens ≌ AsSmall.{1} U.Opens := AsSmall.equiv
    let eps := etaleZariskiRingedToposMorphism U
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    let W : U.Opens := ⊤
    let B := chartSite.obj (opensSite.obj W)
    let hU : IsDeligneMumford (schemeStack chart.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let RU := structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor
    let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism chart.toSource hX hU
    let pull : SheafOfModules.{1} (ringCatSheaf R) ⥤ SheafOfModules.{1} (ringCatSheaf RU) := Sheaf.modulePullback R RU η
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z.object
    let sliceMod := normalChartSliceModules hX Z.object
    let V := opensSite.obj ⊤
    let L := ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val
    let M' := (Sheaf.moduleDirectImage.{1} vU).obj (toFlat.obj N)
    ∀ (M : SheafOfModules.{1} (ringCatSheaf RU))
      (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj L ≅ schemeEtaleZariskiModulePresheaf chart.U M)
      (mEt : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj L ≅ schemeEtaleZariskiModulePresheaf chart.U (sliceMod.obj M'))
      (ordinary : pull ≅ res ⋙ sliceMod) (b : M ≅ sliceMod.obj M')
      (γ : pull.obj Y₀ ⟶ M) {Y₁ : SheafOfModules.{1} (ringCatSheaf R)} (iso : Y₁ ≅ Y₀) (f : res.obj Y₁ ⟶ M'),
      let conormalIso := chart.i.conormalObjIsoPullbackKer.symm
      let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
        uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj chart.i.conormal.obj.val :=
        PresheafOfModules.homMk
          (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
            AddCommGrpCat.uliftFunctor.{1, 0})
          (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
      HEq mEt.hom (conormalLift ≫ model.hom) →
      normalChartModulePullbackComparison hX Z.object ordinary →
      (∀ (W₀ : chart.U.Opens) (x : L.obj (op W₀)),
        ((Sheaf.moduleDirectImage eps).map b.hom).val.app (op (opens.functor.obj W₀))
          (r.hom.app (op W₀) (ULift.up x)) = mEt.hom.app (op W₀) (ULift.up x)) →
      ordinary.hom.app Y₁ ≫ sliceMod.map f = (pull.map iso.hom ≫ γ) ≫ b.hom →
      ∃ P : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object))).obj.obj (op q),
      (geometricChartComparison A qb v.geometric d Z).hom.app (op q) P =
        ((sheafificationAdjunction K (Type 1)).unit.app (yoneda.obj q)).app (op q) (𝟙 q) ∧
      ∀ V' : Over q, ∃
        (pt : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B.left))).obj.obj (op V'.left))
        (t : (vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj
          (yoneda.obj B))).obj.obj (op V')),
        (v.geometric.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map B.hom))).hom.app (op V'.left) pt =
          (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object))).obj.map V'.hom.op P ∧
        ChartPointsMatch Z.object q R O v rEt rFl vU square eEt eFl (B := B) (W := V') pt t ∧
        ∀ (s : N.obj.val.obj (op W)) (A' : Over q) (κ : V' ⟶ A')
          (T : Scheme.{0}) (hT : (AsSmall.down.obj A'.left).base.left = T) (u : T ⟶ chart.U)
          (ν : Over.mk u ⟶ Over.mk chart.i.normalConeToBase)
          (j : Over.mk chart.i.normalConeToBase ⟶
            ((relativeSpecSymmetricAlgebraAddGrp chart.U).obj (op N)).X)
          (_ : let ν' : Over.mk u ⟶ (MorphismProperty.Over.forget _ _ chart.U).obj chart.i.normalConeOver := ν
            relativeSpecSymmetricAlgebraPullbackHomEquiv N (Over.mk u) (ν ≫ j) =
              ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv
                N.obj (𝟙_ T.Modules)).symm
                  (relativeSpecSymmetricAlgebraHomAddEquiv N (Over.mk u)
                    (ν' ≫ (MorphismProperty.Over.forget _ _ chart.U).map chart.i.normalConeToNormalSheafOver)))
          (g : (normalSheafChartTests F q sameScheme).obj V' ⟶ Over.mk u)
          (_ : g.left = (AsSmall.down.map κ.left).base.left ≫ eqToHom hT)
          (ξ : (SheafOfModules.dual (toFlat.obj N)).val.obj (op V'))
          (_ : isChartFlatDualPoint F site q sameScheme N V' (g ≫ ν ≫ j) ξ)
          (hΓ : O.obj.obj (op A'.left) = CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op T)))),
          ∀ (ι : 𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z.object))) ⟶ res.obj Y₀)
          (e : Y₀.val.obj (op Z.object))
          (pair : (sectionPairPresheaf chart.toSource Z.object hX hU).obj (op V)),
          (∃ f : B.left ⟶ Z.object, f = B.hom ∧ pair.1 = EtaleSiteHom.φ f ∧
            ∀ (Q : Scheme.{0}ᵒᵖ) (z : V.V.obj.obj Q),
              HEq (((Pseudofunctor.StrongTrans.isoApp pair.2.symm ⟨Q⟩).hom.toNatTrans).app
                (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
          γ.val.app (op V) (etaleSectionPullbackPub chart.toSource hX hU Y₀ Z.object V pair e) =
            (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (r.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app chart.i.conormalObjIsoPullbackKer.hom ⊤ s))) →
          ι.val.app (op (Over.mk (𝟙 Z.object))) (1 : (ringCatSheaf (R.over Z.object)).obj.obj (op (Over.mk (𝟙 Z.object)))) = e →
          let xs := f.val.app (op B) ((ι ≫ res.map iso.inv).val.app (op B) (1 : (ringCatSheaf (R.over Z.object)).obj.obj (op B)))
          evaluateSheafDualSection (O.over q) (toFlat.obj N) V'
            (evaluateDirectImageSection
              (F := ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))) ⋙
                sheafCompose (K.over q) (forget AddCommGrpCat.{1})).obj (toFlat.obj N))
              vU.geometric t xs) ξ =
          (ringCatSheaf O).obj.map κ.left.op (show (ringCatSheaf O).obj.obj (op A'.left) from
            (eqToHom hΓ.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op T))) ⟶ _)
              (ULift.up (normalConeSectionValue chart.i (Over.mk u) ν s))) := by
  refine fun v d rEt rFl vU square eEt eFl sameScheme model hm M r mEt ordinary b γ Y₁ iso f hc ho hb hf => ?_
  have top := chartTopScalar F hF hStk site hX chart v d rEt rFl vU square eEt eFl sameScheme model hm
  refine top.elim fun P hP => ⟨P, hP.1, fun V' => ?_⟩
  refine (hP.2 V').elim fun pt hp => hp.elim fun t ht => ⟨pt, t, ht.1, ht.2.1, ?_⟩
  refine fun s A' κ T hT u ν j hj g hg ξ hξ hΓ ι e pair hp' hγ he => ?_
  have value := ht.2.2 s A' κ T hT u ν j hj g hg ξ hξ hΓ
  have step := chartFrameCoefficient_conormal hX chart Y₀
  set_option backward.isDefEq.respectTransparency true in
  · with_reducible_and_instances
      have coeff₀ := @step M _ r mEt ordinary b γ
      have coeff₁ := coeff₀ iso f model hc ho hb hf
      have combined := coeff₁ s ι e pair hp' hγ he
      exact (evaluateDirectImageSection_dual_congr vU t ξ combined).trans value

end HodgeAtoms.Stack
