module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardNormalizedSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedChartData.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDataQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_module_direct_image_base_change

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

/-- The module map between slices acts on sections by pulling back the given
map of coefficients, after identifying the bases of the two test objects. -/
def chartFlatSectionChange {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) {W W' : AsSmall.{1} F.CoGrothendieck} (j : W' ⟶ W)
    {V V' : Scheme.{0}} {f : V' ⟶ V} (M : QuasicoherentSheaf V) (N : QuasicoherentSheaf V')
    (δ₀ : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj)
    {B : Type 1} (m : B) : Prop :=
    let O := site.structureSheafAsSmall.{0,1,1}
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let pr := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj W').base
    let r := flatSlice_vectorModuleRealization F site W
    let r' := flatSlice_vectorModuleRealization F site W'
    let e := r.choose_spec.choose_spec.2.choose
    let e' := r'.choose_spec.choose_spec.2.choose
    let resF := SheafOfModules.overMap (ringCatSheaf O) j
    ∃ (E : QuasicoherentSheaf (down.obj W).base.left)
        (E' : QuasicoherentSheaf (down.obj W').base.left)
        (δ : (Scheme.Modules.pullback (down.map j).base.left).obj E.obj ⟶ E'.obj)
        (μ₀ : resF.obj (r.choose_spec.choose.obj E) ⟶ r'.choose_spec.choose.obj E'),
      HEq E M ∧ HEq E' N ∧ HEq δ δ₀ ∧ HEq μ₀ m ∧
      ∀ (B : Over W') (x : (r.choose_spec.choose.obj E).val.obj (op ((Over.map j).obj B))),
        let h := (pr.obj B).hom
        ((e'.hom.app E').app (op B) (μ₀.val.app (op B) x)).down =
          ((Scheme.Modules.pullback h).map δ).app ⊤
            (((Scheme.Modules.pullbackComp h (down.map j).base.left).inv.app E.obj).app ⊤
              (((e.hom.app E).app (op ((Over.map j).obj B)) x).down))

section
attribute [-instance] ReflQuiver.toQuiver CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
variable {C : Type 1} [SmallCategory C] (J : GrothendieckTopology C)
    {U V : C} (j : V ⟶ U)

variable (O : Sheaf J CommRingCat.{1})
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify (J.over U) AddCommGrpCat.{1}]
    [HasSheafify (J.over V) AddCommGrpCat.{1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of conormal maps on the two slices for the prescribed module change. -/
def chartSliceConormalSquare
    {E : Type 1} [SmallCategory E] {I : GrothendieckTopology E}
    (R : Sheaf I CommRingCat.{1}) (P₁ P₂ : E)
    [I.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasWeakSheafify I AddCommGrpCat.{1}] [I.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    (v₀ : Sheaf.RingedToposMorphism R O)
    (X₀ : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))
    [HasWeakSheafify (I.over P₁) AddCommGrpCat.{1}]
    [(I.over P₁).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₁)))]
    [HasWeakSheafify (I.over P₂) AddCommGrpCat.{1}]
    [(I.over P₂).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₂)))]
    [HasSheafify I (Type 1)] [HasSheafify J (Type 1)]
    (g₀ : P₂ ⟶ P₁)
    {a₁ : v₀.geometric.L.obj ((presheafToSheaf I (Type 1)).obj (CategoryTheory.yoneda.obj P₁)) ⟶
      (presheafToSheaf J (Type 1)).obj (CategoryTheory.yoneda.obj U)}
    {a₂ : v₀.geometric.L.obj ((presheafToSheaf I (Type 1)).obj (CategoryTheory.yoneda.obj P₂)) ⟶
      (presheafToSheaf J (Type 1)).obj (CategoryTheory.yoneda.obj V)}
    [IsIso a₁] [IsIso a₂]
    (d₁₀ : ChartSliceData R O v₀ P₁ U a₁) (d₂₀ : ChartSliceData R O v₀ P₂ V a₂)
    (hnat : v₀.geometric.L.map ((presheafToSheaf I (Type 1)).map (CategoryTheory.yoneda.map g₀)) ≫
        a₁ = a₂ ≫ (presheafToSheaf J (Type 1)).map (CategoryTheory.yoneda.map j))
    {M₁ G₁ : SheafOfModules.{1} (ringCatSheaf (O.over U))} {M₂ G₂ : SheafOfModules.{1} (ringCatSheaf (O.over V))} (du : M₁ ⟶ G₁) (dv : M₂ ⟶ G₂)
    (m : (SheafOfModules.overMap (ringCatSheaf O) j).mapArrow.obj (Arrow.mk du) ⟶ Arrow.mk dv)
    (hu hv : {B : Type 1} → B → Prop) : Prop :=
    isNormalizedSliceRestriction R P₁ d₁₀.rEt d₁₀.eEt d₁₀.hModuleEt →
    isNormalizedSliceRestriction O U d₁₀.rFl d₁₀.eFl d₁₀.hModuleFl →
    isNormalizedSliceRestriction R P₂ d₂₀.rEt d₂₀.eEt d₂₀.hModuleEt →
    isNormalizedSliceRestriction O V d₂₀.rFl d₂₀.eFl d₂₀.hModuleFl →
    let E₁ := SheafOfModules.overFunctor.{1} (ringCatSheaf R) P₁
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).1.2
    let _ : E₁.Additive := { map_add := by intros; rfl }
    let L₁ := (E₁.mapDerivedCategory (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over P₁)))).obj X₀
    let d₁ := (Sheaf.moduleDirectImage d₁₀.vA).map du
    ∀ (c₁ : NormalChartTransitivityData d₁ L₁),
    let E₂ := SheafOfModules.overFunctor.{1} (ringCatSheaf R) P₂
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₂).1.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₂).1.2
    let _ : E₂.Additive := { map_add := by intros; rfl }
    let L₂ := (E₂.mapDerivedCategory (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over P₂)))).obj X₀
    let d₂ := (Sheaf.moduleDirectImage d₂₀.vA).map dv
    ∀ (c₂ : NormalChartTransitivityData d₂ L₂),
    hu c₁.conormalMap → hv c₂.conormalMap →
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).2 g₀ |>.1
    let _ := (sliceModuleRestriction_exact (ringCatSheaf R) P₁).2 g₀ |>.2
    let _ : (SheafOfModules.overMap.{1} (ringCatSheaf R) g₀).Additive := ⟨by intros; rfl⟩
    let _ : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf R).over P₁)) :=
      inferInstanceAs (HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₁))))
    let _ : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf R).over P₂)) :=
      inferInstanceAs (HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over P₂))))
    let P : SheafOfModules.{1} (ringCatSheaf (R.over P₁)) ⥤ SheafOfModules.{1} (ringCatSheaf (R.over P₂)) :=
      SheafOfModules.overMap.{1} (ringCatSheaf R) g₀
    let H := chartSliceModuleDirectImageBaseChangeIso v₀ g₀ j a₁ a₂ d₁₀ d₂₀ hnat
    ∀ (β : P.mapArrow.obj (Arrow.mk d₁) ⟶ Arrow.mk d₂),
      β.left = H.inv.app M₁ ≫ (Sheaf.moduleDirectImage d₂₀.vA).map m.left →
      β.right = H.inv.app G₁ ≫ (Sheaf.moduleDirectImage d₂₀.vA).map m.right →
      let z := (derivedTwoTermRestrictionIso P (-1) (a := Arrow.mk d₁) (Iso.refl _)).inv ≫
        (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (R.over P₂))) (-1) ⋙ DerivedCategory.Q).map β
      P.mapDerivedCategory.map c₁.conormalMap ≫ z =
        (derivedSliceModuleRestrictionComp (ringCatSheaf R) g₀).hom.app X₀ ≫ c₂.conormalMap
end

attribute [-instance] ReflQuiver.toQuiver CategoryTheory.Regular.toHasFiniteLimits smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A chart comparison is realized by normalized conormal data with this differential. -/
structure chartSliceConormalWitness {Base : Scheme.{0}}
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
    (u : RelativeConeEmbeddingChart p) {Hu : QuasicoherentSheaf u.U}
    (du : @Scheme.Hom.conormal _ _ u.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion) ⟶ Hu)
    (datu :
      let : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
      letI idu : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck := ⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩
      letI wu := (map u.toSource).obj idu
      letI O := site.structureSheafAsSmall.{0,1,1}
      letI X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
      letI R := structureSheafCommRing X
      letI v₀ := bigFlatToSmallEtaleRingedTopos F hF hStk site hDM
      letI qu := (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj wu
      letI Zu := normalSheafChartEtaleObject u
      letI chartMapu := geometricChartComparison
        (inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object))
        (schemeChartToBigFlat F ⋙ AsSmall.up.{0,1,1}) v₀.geometric
        (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose Zu
      ChartSliceData R O v₀ Zu.object qu chartMapu)
    {B : Type 1} (m₀ : B) : Prop where
  /-- A comparison supplied by the normalized chart. -/
  out :
    let : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    letI idu : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck := ⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩
    letI wu := (map u.toSource).obj idu
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let R := structureSheafCommRing X
    let v₀ := bigFlatToSmallEtaleRingedTopos F hF hStk site hDM
    let qu := (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj wu
    let sameSchemeu : (AsSmall.down.obj qu).base.left = u.U := wu.fiber.2
    let conormalu := @Scheme.Hom.conormal _ _ u.i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion)
    let Zu := normalSheafChartEtaleObject u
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
    let RUu := ringCatSheaf (R.over Zu.object)
    let EtUu := SheafOfModules.{1} RUu
    let := derivedSheafLocallySmall RUu
    let locEtUu : HasDerivedCategory.{1} EtUu :=
        MorphismProperty.hasLocalizationOfLocallySmall
          (HomologicalComplex.quasiIso EtUu (ComplexShape.up ℤ))
          (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtUu))
    ∃ (hG : ((Scheme.Modules.pullback u.i).obj Ωu).IsQuasicoherent)
      (dQC : conormalu ⟶ (⟨(Scheme.Modules.pullback u.i).obj Ωu, hG⟩ :
        QuasicoherentSheaf u.U)),
      Hu = ⟨(Scheme.Modules.pullback u.i).obj Ωu, hG⟩ ∧ HEq dQC du ∧
    let normalizedChartMap := @normalChartFlatConormalComparison Base F hF hStk site hDM S p hS A
      u presentationu chartPresentationu inferInstance locPu Ωu
      omegaModelu.choose_spec.2.some
      v₀ (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose datu.rEt datu.rFl datu.vA datu.square datu.eEt datu.eFl sameSchemeu
      conormalu.property hG dQC locEtUu
    ∃ mMap, normalizedChartMap mMap ∧ HEq mMap m₀

end HodgeAtoms.Stack.CotangentLocal
