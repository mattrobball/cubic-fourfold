module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardNormalizedSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPush
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceArrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedChartOfConormal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartNormalizedSquare.api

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

set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

/- Points of a relative symmetric spectrum, read as the sections of a sheaf on a slice. -/
set_option quotPrecheck false in
local notation "Points(" F ", " W ", " q ", " hq ", " E ", " B ")" =>
  ((normalSheafChartTests (U := W) F q hq).op ⋙
      CategoryTheory.yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp W).obj (op E)).X ⋙ uliftFunctor.{1,0} ≅
    (B).obj ⋙ forget AddCommGrpCat.{1})

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
/-- Normalized comparisons on two charts agree after the transposed map of their
dual quotients and restriction to the smaller flat slice. -/
theorem normalizedChartSlice_natural {Base : Scheme.{0}}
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
    (hHu : Scheme.Modules.isFiniteLocallyFree u.U Hu.obj)
    (hHv : Scheme.Modules.isFiniteLocallyFree v.U Hv.obj)
    (hdu : IsChartCotangentDifferential hS a u Hu.obj du.hom)
    (hdv : IsChartCotangentDifferential hS a v Hv.obj dv.hom)
    (dG : (Scheme.Modules.pullback kc.ambient.chartMap).obj Hu.obj ⟶ Hv.obj)
    (hG : IsInducedCotangentTransition hS a u.i v.i kc.ambient.chartMap kc.ambient.ambientMap
      u.toTarget v.toTarget u.smooth v.smooth kc.ambient.overTarget kc.ambient.commutingSquare
      Hu.obj Hv.obj dG)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1}))) ℤ)
    (hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))).objPreimage
        ((DmStackDualComplex F hF hStk site hDM (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM)
          (derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op (A.cotangentObject hDM hS)))) :
    let h := kc.ambient.chartMap
    let dM := @conormalSquareMap _ _ _ _ u.i v.i h kc.ambient.ambientMap
      u.isClosedImmersion v.isClosedImmersion kc.ambient.commutingSquare
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
    let idv : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck := ⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩
    let idu : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck := ⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩
    let wu := (map u.toSource).obj idu
    let wv := (map v.toSource).obj idv
    ∀ (b : (map (HodgeAtoms.schemeStackMap h)).obj idv ⟶ idu),
    let j : C.obj wv ⟶ C.obj wu :=
      chartSliceArrow F hF hStk u.toSource v.toSource h kc.sourceCell b
    let O := site.structureSheafAsSmall.{0,1,1}
    let trunc := (goodTruncationArrow _).obj Krep
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let P := abelianQuotientStack J t.left t.right t.hom
    let ringU := ringCatSheaf (O.over (C.obj wu))
    let ringV := ringCatSheaf (O.over (C.obj wv))
    let sameU : (AsSmall.down.obj (C.obj wu)).base.left = u.U := wu.fiber.2
    let sameV : (AsSmall.down.obj (C.obj wv)).base.left = v.U := wv.fiber.2
    let toFlatU : QuasicoherentSheaf u.U ⥤ SheafOfModules.{1} ringU :=
      sameU ▸ (flatSlice_vectorModuleRealization F site (C.obj wu)).choose_spec.choose
    let toFlatV : QuasicoherentSheaf v.U ⥤ SheafOfModules.{1} ringV :=
      sameV ▸ (flatSlice_vectorModuleRealization F site (C.obj wv)).choose_spec.choose
    let adu := (SheafOfModules.toSheaf ringU).mapArrow.obj (Arrow.mk
      ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{1} ringU))).map (toFlatU.map du).op))
    let adv := (SheafOfModules.toSheaf ringV).mapArrow.obj (Arrow.mk
      ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{1} ringV))).map (toFlatV.map dv).op))
    ∀ (pHu : Points(F, u.U, C.obj wu, sameU, Hu, adu.left))
      (pEu : Points(F, u.U, C.obj wu, sameU, @Scheme.Hom.conormal _ _ u.i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion), adu.right))
      (pHv : Points(F, v.U, C.obj wv, sameV, Hv, adv.left))
      (pEv : Points(F, v.U, C.obj wv, sameV, @Scheme.Hom.conormal _ _ v.i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion), adv.right)),
      isChartFlatDualPointIdentification F site (C.obj wu) sameU _
        (fun V x => pHu.hom.app (op V) (ULift.up x)) →
      isChartFlatDualPointIdentification F site (C.obj wu) sameU _
        (fun V x => pEu.hom.app (op V) (ULift.up x)) →
      isChartFlatDualPointIdentification F site (C.obj wv) sameV _
        (fun V x => pHv.hom.app (op V) (ULift.up x)) →
      isChartFlatDualPointIdentification F site (C.obj wv) sameV _
        (fun V x => pEv.hom.app (op V) (ULift.up x)) →
    ∀ (τ : abelianQuotientStack (J.over (C.obj wv)) adv.left adv.right adv.hom ⟶
        (Over.map j).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over (C.obj wu)) adu.left adu.right adu.hom)),
      IsTransposedChartPush F j sameU sameV (specMap h Hu Hv dG)
        (specMap h (@Scheme.Hom.conormal _ _ u.i
          (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion))
          (@Scheme.Hom.conormal _ _ v.i
            (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion)) dM)
        pHu pEu pHv pEv τ →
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
  -- Normalization of both slice maps suffices for any representative.
  clear hRep
  have hCon := chartSliceConormal_natural_of_normalized F hF hStk site hDM hS p A a u v kc du dv
    hHu hHv hdu hdv dG hG (chartSliceConormal_normalized F hF hStk site hDM hS p A a u v kc)
  have q := normalizedChartSlice_of_conormal F hF hStk site hDM hS p A a u v kc du dv
    hdu hdv dG hG hCon Krep
  refine fun b pHu pEu pHv pEv hIdHu hIdEu hIdHv hIdEv τ hτ su sv hu hv change hc hc' => ?_
  with_reducible_and_instances
    exact q b pHu pEu pHv pEv hIdHu hIdEu hIdHv hIdEv τ hτ su sv hu hv change hc hc'
end HodgeAtoms.Stack.CotangentLocal
