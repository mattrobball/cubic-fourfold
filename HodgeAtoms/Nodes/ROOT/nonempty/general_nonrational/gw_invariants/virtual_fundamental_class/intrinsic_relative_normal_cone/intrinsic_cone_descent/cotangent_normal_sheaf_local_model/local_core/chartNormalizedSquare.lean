module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartRestrictionSquareAt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormal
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

attribute [local irreducible] Sheaf.moduleDirectImage
set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.Functor.mapArrow CategoryTheory.Arrow.mk
attribute [-instance] ReflQuiver.toQuiver CategoryTheory.Regular.toHasFiniteLimits smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
-- As for IsChartSliceConormalNatural, identify the slice and chart sheaf instances.
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Compatibility on the étale slices for two specified normalized conormal maps.
The components of the comparison are identified by base change from the flat sections. -/
def IsNormalizedChartConormalSquare {Base : Scheme.{0}}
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
    : Prop :=
    letI h := kc.ambient.chartMap
    let dM := @conormalSquareMap _ _ _ _ u.i v.i h kc.ambient.ambientMap
      u.isClosedImmersion v.isClosedImmersion kc.ambient.commutingSquare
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
    letI _locEtUu : HasDerivedCategory.{1} EtUu :=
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
    letI _locEtUv : HasDerivedCategory.{1} EtUv :=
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
    (AsSmall.down.map j).base.left ≫ eqToHom sameSchemeu = eqToHom sameSchemev ≫ h →
    let hPu := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj u.P)
    let hChartu := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj u.U)
    let RPu := ringCatSheaf (structureSheafCommRing (schemeStack u.P).toSchPseudofunctor)
    let locPu : HasDerivedCategory.{1} (SheafOfModules.{1} RPu) :=
        letI := derivedSheafLocallySmall RPu
        MorphismProperty.hasLocalizationOfLocallySmall
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
          (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RPu)))
    let presentationu := RelativeDmCotangentPresentation.ofSmoothAtlas (f := u.toTarget) hPu hS a
    let chartPresentationu :=
        RelativeDmCotangentPresentation.ofSmoothAtlas (f := u.toSource.vcomp p) hChartu hS a
    let omegaModelu := @smoothSchemeCotangentDegreeZero S hS u.P u.toTarget hPu u.smooth
        (hS.diagonal u.P u.toTarget) a locPu
    let Ωu := omegaModelu.choose
    ∀ (hgu : ((Scheme.Modules.pullback u.i).obj Ωu).IsQuasicoherent),
    let Hu : QuasicoherentSheaf u.U := ⟨(Scheme.Modules.pullback u.i).obj Ωu, hgu⟩
    ∀ (du : conormalu ⟶ Hu),
    IsChartCotangentDifferential hS a u Hu.obj du.hom →
    let normalizedChartMapu := @normalChartFlatConormalComparison Base F hF hStk site hDM S p hS A
      u presentationu chartPresentationu locEt locPu Ωu
      omegaModelu.choose_spec.2.some
      v₀ (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose datu.rEt datu.rFl datu.vA datu.square datu.eEt datu.eFl sameSchemeu
      conormalu.property hgu du _locEtUu
    let hPv := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj v.P)
    let hChartv := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj v.U)
    let RPv := ringCatSheaf (structureSheafCommRing (schemeStack v.P).toSchPseudofunctor)
    let locPv : HasDerivedCategory.{1} (SheafOfModules.{1} RPv) :=
        letI := derivedSheafLocallySmall RPv
        MorphismProperty.hasLocalizationOfLocallySmall
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
          (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RPv)))
    let presentationv := RelativeDmCotangentPresentation.ofSmoothAtlas (f := v.toTarget) hPv hS a
    let chartPresentationv :=
        RelativeDmCotangentPresentation.ofSmoothAtlas (f := v.toSource.vcomp p) hChartv hS a
    let omegaModelv := @smoothSchemeCotangentDegreeZero S hS v.P v.toTarget hPv v.smooth
        (hS.diagonal v.P v.toTarget) a locPv
    let Ωv := omegaModelv.choose
    ∀ (hgv : ((Scheme.Modules.pullback v.i).obj Ωv).IsQuasicoherent),
    let Hv : QuasicoherentSheaf v.U := ⟨(Scheme.Modules.pullback v.i).obj Ωv, hgv⟩
    ∀ (dv : conormalv ⟶ Hv),
    IsChartCotangentDifferential hS a v Hv.obj dv.hom →
    let normalizedChartMapv := @normalChartFlatConormalComparison Base F hF hStk site hDM S p hS A
      v presentationv chartPresentationv locEt locPv Ωv
      omegaModelv.choose_spec.2.some
      v₀ (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose datv.rEt datv.rFl datv.vA datv.square datv.eEt datv.eFl sameSchemev
      conormalv.property hgv dv _locEtUv
    ∀ (dG : (Scheme.Modules.pullback kc.ambient.chartMap).obj Hu.obj ⟶ Hv.obj),
    IsInducedCotangentTransition hS a u.i v.i kc.ambient.chartMap kc.ambient.ambientMap
      u.toTarget v.toTarget u.smooth v.smooth kc.ambient.overTarget kc.ambient.commutingSquare
      Hu.obj Hv.obj dG →
    ∀ [IsIso chartMapu] [IsIso chartMapv]
      (hnat : v₀.geometric.L.map ((presheafToSheaf (etaleTopology X) (Type 1)).map (CategoryTheory.yoneda.map g)) ≫
        chartMapu = chartMapv ≫ (presheafToSheaf J (Type 1)).map (CategoryTheory.yoneda.map j)),
    let resF := SheafOfModules.overMap (ringCatSheaf O) j
    ∀ (s : resF.mapArrow.obj (Arrow.mk (toFlatu.map du)) ⟶ Arrow.mk (toFlatv.map dv)),
    chartFlatSectionChange F site j (f := h) conormalu conormalv dM s.left →
    chartFlatSectionChange F site j (f := h) Hu Hv dG s.right →
    let d₁ := (Sheaf.moduleDirectImage datu.vA).map (toFlatu.map du)
    let d₂ := (Sheaf.moduleDirectImage datv.vA).map (toFlatv.map dv)
    let E₁ := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Zu.object
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) Zu.object).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) Zu.object).1.2
    let _ : E₁.Additive := { map_add := by intros; rfl }
    let L₁ := (E₁.mapDerivedCategory (C₂ := EtUu)).obj L
    ∀ (mmu : L₁ ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor EtUu (-1)).obj (Arrow.mk d₁))),
    normalizedChartMapu mmu →
    let E₂ := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Zv.object
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) Zv.object).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) Zv.object).1.2
    let _ : E₂.Additive := { map_add := by intros; rfl }
    let L₂ := (E₂.mapDerivedCategory (C₂ := EtUv)).obj L
    ∀ (mmv : L₂ ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor EtUv (-1)).obj (Arrow.mk d₂))),
    normalizedChartMapv mmv →
    let P : SheafOfModules.{1} RUu ⥤ SheafOfModules.{1} RUv := SheafOfModules.overMap (ringCatSheaf R) g
    let H := chartSliceModuleDirectImageBaseChangeIso v₀ (V := qu) (V' := qv) g j chartMapu chartMapv datu datv hnat
    ∀ (β : P.mapArrow.obj (Arrow.mk d₁) ⟶ Arrow.mk d₂),
      β.left = (H.inv.app (toFlatu.obj conormalu) ≫ (Sheaf.moduleDirectImage datv.vA).map s.left) →
      β.right = (H.inv.app (toFlatu.obj Hu) ≫ (Sheaf.moduleDirectImage datv.vA).map s.right) →
      chartRestrictionSquareAt R Zu.object Zv.object g L β mmu mmv
end HodgeAtoms.Stack.CotangentLocal
