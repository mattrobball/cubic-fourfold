module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatSquareTranspose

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
/-- A transposed chart push for commuting differentials is realized by a square
of modules inducing the prescribed transition on conormal and smooth sections. -/
theorem normalizedChartSlice_chartTranspose {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    {S : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (u v : RelativeConeEmbeddingChart p)
    (kc : NormalSheafChartChange p mapComp v u)
    {Hu : QuasicoherentSheaf u.U} {Hv : QuasicoherentSheaf v.U}
    (du : @Scheme.Hom.conormal _ _ u.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion) ⟶ Hu)
    (dv : @Scheme.Hom.conormal _ _ v.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion) ⟶ Hv)
    (dG : (Scheme.Modules.pullback kc.ambient.chartMap).obj Hu.obj ⟶ Hv.obj) :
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
    letI J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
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
    (Scheme.Modules.pullback h).map du.hom ≫ dG = dM ≫ dv.hom →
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
    (by
      with_reducible_and_instances
        exact IsModuleQuotientTranspose J j O (toFlatU.map du) (toFlatV.map dv) τ
          (fun {_} x => chartFlatSectionChange F site j (f := h)
            (@Scheme.Hom.conormal _ _ u.i (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion))
            (@Scheme.Hom.conormal _ _ v.i (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion)) dM x)
          (fun {_} x => chartFlatSectionChange F site j (f := h) Hu Hv dG x) : Prop) := by
  refine fun b comm pHu pEu pHv pEv hIdHu hIdEu hIdHv hIdEv τ hτ => ?_
  let _ : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  have hj := chartSliceArrow_base F hF hStk u.toSource v.toSource kc.ambient.chartMap kc.sourceCell b
  have ht := flatSliceChartSquareTranspose (V := u.U) (V' := v.U) F site
    (chartSliceArrow F hF hStk u.toSource v.toSource kc.ambient.chartMap kc.sourceCell b)
    ((map u.toSource).obj (⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩ :
      (schemeStack u.U).toSchPseudofunctor.CoGrothendieck)).fiber.2
    ((map v.toSource).obj (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ :
      (schemeStack v.U).toSchPseudofunctor.CoGrothendieck)).fiber.2
    kc.ambient.chartMap hj du dv
    (@conormalSquareMap _ _ _ _ u.i v.i kc.ambient.chartMap kc.ambient.ambientMap
      u.isClosedImmersion v.isClosedImmersion kc.ambient.commutingSquare) dG comm
  with_reducible_and_instances
    exact ht pEu pEv pHu pHv hIdEu hIdEv hIdHu hIdHv τ hτ
end HodgeAtoms.Stack.CotangentLocal
