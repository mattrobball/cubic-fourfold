module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardNormalizedSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPush
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceArrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions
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

attribute [-instance] ReflQuiver.toQuiver CategoryTheory.Regular.toHasFiniteLimits smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized étale conormal maps commute with a chart change whose
coefficient maps act by pullback on flat sections. -/
def IsChartSliceConormalNatural {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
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
    : Prop :=
    letI h := kc.ambient.chartMap
    let dM := @conormalSquareMap _ _ _ _ u.i v.i h kc.ambient.ambientMap
      u.isClosedImmersion v.isClosedImmersion kc.ambient.commutingSquare
    (Scheme.Modules.pullback h).map du.hom ≫ dG = dM ≫ dv.hom →
    let : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    letI C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
    letI idv : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck := ⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩
    letI idu : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck := ⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩
    letI wu := (map u.toSource).obj idu
    letI wv := (map v.toSource).obj idv
    ∀ (b : (map (HodgeAtoms.schemeStackMap h)).obj idv ⟶ idu),
    letI j : C.obj wv ⟶ C.obj wu :=
      chartSliceArrow F hF hStk u.toSource v.toSource h kc.sourceCell b
    letI O := site.structureSheafAsSmall.{0,1,1}
    letI J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    letI X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    letI R := structureSheafCommRing X
    letI v₀ := bigFlatToSmallEtaleRingedTopos F hF hStk site hDM
    let L := A.cotangentObject hDM hS
    letI qu := (schemeChartToBigFlat F ⋙ AsSmall.up.{0,1,1}).obj (normalSheafChartEtaleObject u)
    let sameSchemeu : (AsSmall.down.obj qu).base.left = u.U := wu.fiber.2
    let Oqu := O.over qu
    let Flqu := SheafOfModules.{1} (ringCatSheaf Oqu)
    let toFlatu : QuasicoherentSheaf u.U ⥤ Flqu :=
      sameSchemeu ▸ (flatSlice_vectorModuleRealization F site qu).choose_spec.choose
    let conormalu := @Scheme.Hom.conormal _ _ u.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion)
    letI Zu := normalSheafChartEtaleObject u
    let RUu := ringCatSheaf (R.over Zu.object)
    let EtUu := SheafOfModules.{1} RUu
    let := derivedSheafLocallySmall RUu
    let _locEtUu : HasDerivedCategory.{1} EtUu :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso EtUu (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtUu))
    letI chartMapu := geometricChartComparison
      (inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object))
      (schemeChartToBigFlat F ⋙ AsSmall.up.{0,1,1}) v₀.geometric
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose Zu
    ∀ (datu : ChartSliceData R O v₀ Zu.object qu chartMapu),
    letI qv := (schemeChartToBigFlat F ⋙ AsSmall.up.{0,1,1}).obj (normalSheafChartEtaleObject v)
    let sameSchemev : (AsSmall.down.obj qv).base.left = v.U := wv.fiber.2
    let Oqv := O.over qv
    let Flqv := SheafOfModules.{1} (ringCatSheaf Oqv)
    let toFlatv : QuasicoherentSheaf v.U ⥤ Flqv :=
      sameSchemev ▸ (flatSlice_vectorModuleRealization F site qv).choose_spec.choose
    let conormalv := @Scheme.Hom.conormal _ _ v.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion)
    letI Zv := normalSheafChartEtaleObject v
    let RUv := ringCatSheaf (R.over Zv.object)
    let EtUv := SheafOfModules.{1} RUv
    let := derivedSheafLocallySmall RUv
    let _locEtUv : HasDerivedCategory.{1} EtUv :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso EtUv (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtUv))
    letI chartMapv := geometricChartComparison
      (inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object))
      (schemeChartToBigFlat F ⋙ AsSmall.up.{0,1,1}) v₀.geometric
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose Zv
    ∀ (datv : ChartSliceData R O v₀ Zv.object qv chartMapv),
    letI g : (normalSheafChartEtaleObject v).object ⟶ (normalSheafChartEtaleObject u).object :=
      ⟨AlgSpace.ofScheme.map kc.ambient.chartMap, kc.sourceCell⟩
    ∀ [IsIso chartMapu] [IsIso chartMapv]
      (hnat : v₀.geometric.L.map ((presheafToSheaf (etaleTopology X) (Type 1)).map (CategoryTheory.yoneda.map g)) ≫
        chartMapu = chartMapv ≫ (presheafToSheaf J (Type 1)).map (CategoryTheory.yoneda.map j)),
    let resF := SheafOfModules.overMap (ringCatSheaf O) j
    ∀ (s : resF.mapArrow.obj (Arrow.mk (toFlatu.map du)) ⟶ Arrow.mk (toFlatv.map dv)),
    chartFlatSectionChange F site j (f := h) conormalu conormalv dM s.left →
    chartFlatSectionChange F site j (f := h) Hu Hv dG s.right →
    chartSliceConormalSquare J j O R Zu.object Zv.object v₀ L g datu datv hnat
      (toFlatu.map du) (toFlatv.map dv) s
      (fun {_} w => chartSliceConormalWitness F hF hStk site hDM hS p A a u du datu w)
      (fun {_} w => chartSliceConormalWitness F hF hStk site hDM hS p A a v dv datv w)
end HodgeAtoms.Stack.CotangentLocal
