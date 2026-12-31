module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceArrowMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalApply.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardNormalizedSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceArrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedChartWitness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartQuotientTranspose
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

/- The composition cell of represented stacks, written as in the normal-sheaf local model. -/
set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (CategoryTheory.yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (CategoryTheory.yoneda.map f) (CategoryTheory.yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))

attribute [local irreducible] Sheaf.moduleDirectImage MonoidalClosed.internalHom SheafOfModules.toSheaf
-- Resolve the topology of sliceExtension F in geometricChartComparison_natural.
set_option backward.isDefEq.respectTransparency false in
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
/-- For a commuting chart differential with natural conormal comparisons, a
module transpose identifies the two normalized quotients after restriction. -/
theorem normalizedChartSlice_of_transpose {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas S.toSchPseudofunctor)
    (u v : RelativeConeEmbeddingChart p)
    (kc : NormalSheafChartChange p mapComp v u)
    {Hu : QuasicoherentSheaf u.U} {Hv : QuasicoherentSheaf v.U}
    (du : @Scheme.Hom.conormal _ _ u.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion) ⟶ Hu)
    (dv : @Scheme.Hom.conormal _ _ v.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion) ⟶ Hv)
    (dG : (Scheme.Modules.pullback kc.ambient.chartMap).obj Hu.obj ⟶ Hv.obj)
    (hCon : IsChartSliceConormalNatural F hF hStk site hDM hS p A a u v kc du dv dG)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1}))) ℤ) :
    letI h := kc.ambient.chartMap
    letI dM := @conormalSquareMap _ _ _ _ u.i v.i h kc.ambient.ambientMap
      u.isClosedImmersion v.isClosedImmersion kc.ambient.commutingSquare
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    letI C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
    letI idv : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck := ⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩
    letI idu : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck := ⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩
    letI wu := (map u.toSource).obj idu
    letI wv := (map v.toSource).obj idv
    ∀ (b : (map (HodgeAtoms.schemeStackMap h)).obj idv ⟶ idu),
    letI j : C.obj wv ⟶ C.obj wu :=
      chartSliceArrow F hF hStk u.toSource v.toSource h kc.sourceCell b
    letI O := site.structureSheafAsSmall.{0,1,1}
    letI trunc := (goodTruncationArrow _).obj Krep
    letI t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc
    letI J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    letI P := abelianQuotientStack J t.left t.right t.hom
    letI ringU := ringCatSheaf (O.over (C.obj wu))
    letI ringV := ringCatSheaf (O.over (C.obj wv))
    letI sameU : (AsSmall.down.obj (C.obj wu)).base.left = u.U := wu.fiber.2
    letI sameV : (AsSmall.down.obj (C.obj wv)).base.left = v.U := wv.fiber.2
    letI toFlatU : QuasicoherentSheaf u.U ⥤ SheafOfModules.{1} ringU :=
      sameU ▸ (flatSlice_vectorModuleRealization F site (C.obj wu)).choose_spec.choose
    letI toFlatV : QuasicoherentSheaf v.U ⥤ SheafOfModules.{1} ringV :=
      sameV ▸ (flatSlice_vectorModuleRealization F site (C.obj wv)).choose_spec.choose
    letI adu := (SheafOfModules.toSheaf ringU).mapArrow.obj (Arrow.mk
      ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{1} ringU))).map (toFlatU.map du).op))
    letI adv := (SheafOfModules.toSheaf ringV).mapArrow.obj (Arrow.mk
      ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{1} ringV))).map (toFlatV.map dv).op))
    ∀ (τ : abelianQuotientStack (J.over (C.obj wv)) adv.left adv.right adv.hom ⟶
        (Over.map j).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over (C.obj wu)) adu.left adu.right adu.hom)),
    (by
      with_reducible_and_instances
        exact IsModuleQuotientTranspose J j O (toFlatU.map du) (toFlatV.map dv) τ
          (fun {_} x => chartFlatSectionChange F site j (f := h)
            (@Scheme.Hom.conormal _ _ u.i (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion))
            (@Scheme.Hom.conormal _ _ v.i (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion)) dM x)
          (fun {_} x => chartFlatSectionChange F site j (f := h) Hu Hv dG x) : Prop) →
    (Scheme.Modules.pullback h).map du.hom ≫ dG = dM ≫ dv.hom →
    ∀ (su : abelianQuotientStack (J.over (C.obj wu)) adu.left adu.right adu.hom ⟶
        (Over.forget (C.obj wu)).op.toPseudofunctor.comp P)
      (sv : abelianQuotientStack (J.over (C.obj wv)) adv.left adv.right adv.hom ⟶
        (Over.forget (C.obj wv)).op.toPseudofunctor.comp P),
      IsNormalizedChartSlice F hF hStk site hDM hS p A a u du Krep su →
      IsNormalizedChartSlice F hF hStk site hDM hS p A a v dv Krep sv →
    ∀ (change : (Over.map j).op.toPseudofunctor.comp
          ((Over.forget (C.obj wu)).op.toPseudofunctor.comp P) ⟶
        (Over.forget (C.obj wv)).op.toPseudofunctor.comp P),
      (∀ Z : Over (C.obj wv), (change.app ⟨op Z⟩).toFunctor = 𝟭 _) →
      (∀ {Z W : Over (C.obj wv)} (r : Z ⟶ W) (x : P.obj ⟨op W.left⟩),
        HEq ((change.naturality r.op.toLoc).hom.toNatTrans.app x)
          (𝟙 ((P.map r.left.op.toLoc).toFunctor.obj x))) →
      Nonempty (τ ≫ ((Over.map j).op.toPseudofunctor.whiskerLeft su ≫ change) ≅ sv) := by
  refine fun b τ ht comm su sv hu hv change hc hc' => ?_
  let _ : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  with_reducible_and_instances
    refine (IsNormalizedChartSlice.exists_chartWitness F hF hStk site hDM hS p A a u du Krep su hu).elim fun datu wu8 => ?_
  have heu := wu8.1
  have hflu := wu8.2.1
  refine wu8.2.2.elim fun datau wxu => ?_
  have mu := wxu.2
  have cmpu := wxu.1
  with_reducible_and_instances
    refine (IsNormalizedChartSlice.exists_chartWitness F hF hStk site hDM hS p A a v dv Krep sv hv).elim fun datv wv8 => ?_
  have hev := wv8.1
  have hflv := wv8.2.1
  refine wv8.2.2.elim fun datav wxv => ?_
  have mv := wxv.2
  have cmpv := wxv.1
  let _ : HasDerivedCategory.{2} (Sheaf (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology).over ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map v.toSource).obj (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck)))) AddCommGrpCat.{1}) :=
    HasDerivedCategory.standard _
  let := derivedSheafLocallySmall (ringCatSheaf ((site.structureSheafAsSmall.{0,1,1}).over ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map u.toSource).obj (⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩ : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck)))))
  let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf ((site.structureSheafAsSmall.{0,1,1}).over ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map u.toSource).obj (⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩ : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck)))))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} (ringCatSheaf ((site.structureSheafAsSmall.{0,1,1}).over ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map u.toSource).obj (⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩ : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck)))))) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} (ringCatSheaf ((site.structureSheafAsSmall.{0,1,1}).over ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map u.toSource).obj (⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩ : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck))))))))
  let := derivedSheafLocallySmall (ringCatSheaf ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over (normalSheafChartEtaleObject u).object))
  let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over (normalSheafChartEtaleObject u).object))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over (normalSheafChartEtaleObject u).object))) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over (normalSheafChartEtaleObject u).object)))))
  let := derivedSheafLocallySmall (ringCatSheaf ((site.structureSheafAsSmall.{0,1,1}).over ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map v.toSource).obj (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck)))))
  let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf ((site.structureSheafAsSmall.{0,1,1}).over ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map v.toSource).obj (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck)))))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} (ringCatSheaf ((site.structureSheafAsSmall.{0,1,1}).over ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map v.toSource).obj (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck)))))) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} (ringCatSheaf ((site.structureSheafAsSmall.{0,1,1}).over ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map v.toSource).obj (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck))))))))
  let := derivedSheafLocallySmall (ringCatSheaf ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over (normalSheafChartEtaleObject v).object))
  let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over (normalSheafChartEtaleObject v).object))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over (normalSheafChartEtaleObject v).object))) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over (normalSheafChartEtaleObject v).object)))))
  let iu := geometricChartComparison_isIso (inducedFunctor (fun a : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor => a.object))
    (schemeChartToBigFlat F ⋙ AsSmall.up.{0,1,1}) (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM).geometric
    (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose (normalSheafChartEtaleObject u)
  let iv := geometricChartComparison_isIso (inducedFunctor (fun a : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor => a.object))
    (schemeChartToBigFlat F ⋙ AsSmall.up.{0,1,1}) (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM).geometric
    (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose (normalSheafChartEtaleObject v)
  have hnat := geometricChartComparison_natural (inducedFunctor (fun a : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor => a.object))
    (schemeChartToBigFlat F ⋙ AsSmall.up.{0,1,1}) (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM).geometric
    (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose
    (normalSheafChartEtaleObject v) (normalSheafChartEtaleObject u) (InducedCategory.homMk (⟨AlgSpace.ofScheme.map kc.ambient.chartMap, kc.sourceCell⟩ :
      EtaleSiteHom (normalSheafChartEtaleObject v).object (normalSheafChartEtaleObject u).object))
  have hmap := chartSliceArrow_map F hF hStk u v kc.ambient.chartMap kc.sourceCell b
  rw [hmap] at hnat
  have qhead := moduleQuotient_chartTranspose ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology) (chartSliceArrow F hF hStk u.toSource v.toSource kc.ambient.chartMap kc.sourceCell b) (site.structureSheafAsSmall.{0,1,1}) (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (normalSheafChartEtaleObject u).object (normalSheafChartEtaleObject v).object (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM) (A.cotangentObject hDM hS)
    (⟨AlgSpace.ofScheme.map kc.ambient.chartMap, kc.sourceCell⟩ :
      EtaleSiteHom (normalSheafChartEtaleObject v).object (normalSheafChartEtaleObject u).object) datu datv
  have qnat := qhead hnat
  have qcmp := qnat heu hflu hev hflv Krep
    ((@Eq.rec Scheme.{0} (AsSmall.down.obj ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map u.toSource).obj (⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩ : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck)))).base.left (fun W _ => QuasicoherentSheaf W ⥤ SheafOfModules.{1} (ringCatSheaf ((site.structureSheafAsSmall.{0,1,1}).over ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map u.toSource).obj (⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩ : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck))))))
      (flatSlice_vectorModuleRealization F site ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map u.toSource).obj (⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩ : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck)))).choose_spec.choose
      u.U ((map u.toSource).obj (⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩ : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck)).fiber.2).map du)
    ((@Eq.rec Scheme.{0} (AsSmall.down.obj ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map v.toSource).obj (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck)))).base.left (fun W _ => QuasicoherentSheaf W ⥤ SheafOfModules.{1} (ringCatSheaf ((site.structureSheafAsSmall.{0,1,1}).over ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map v.toSource).obj (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck))))))
      (flatSlice_vectorModuleRealization F site ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map v.toSource).obj (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck)))).choose_spec.choose
      v.U ((map v.toSource).obj (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck)).fiber.2).map dv)
  with_reducible_and_instances
    have qa := qcmp su sv change hc hc' τ
  have hh := IsChartSliceConormalNatural.apply F hF hStk site hDM hS p A a u v kc du dv dG hCon
  with_reducible_and_instances
    have hh₀ := @hh comm b datu datv iu iv
  have hsq₀ := hh₀ hnat
  let j := chartSliceArrow F hF hStk u.toSource v.toSource kc.ambient.chartMap kc.sourceCell b
  let dM := @conormalSquareMap _ _ _ _ u.i v.i kc.ambient.chartMap kc.ambient.ambientMap
    u.isClosedImmersion v.isClosedImmersion kc.ambient.commutingSquare
  let M := @Scheme.Hom.conormal _ _ u.i (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion)
  let N := @Scheme.Hom.conormal _ _ v.i (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion)
  have qb := qa
    (fun {_} m => chartFlatSectionChange F site j (f := kc.ambient.chartMap) M N dM m)
    (fun {_} m => chartFlatSectionChange F site j (f := kc.ambient.chartMap) Hu Hv dG m)
    (fun {_} m => chartSliceConormalWitness F hF hStk site hDM hS p A a u du datu m)
    (fun {_} m => chartSliceConormalWitness F hF hStk site hDM hS p A a v dv datv m)
  with_reducible_and_instances
    exact qb ht hsq₀ datau cmpu datav cmpv mu mv
end HodgeAtoms.Stack.CotangentLocal
