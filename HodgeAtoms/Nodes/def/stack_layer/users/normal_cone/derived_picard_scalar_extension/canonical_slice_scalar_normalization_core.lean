module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_normalized_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.module_restriction_truncation_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.canonical_slice_scalar_normalization_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.over_pullback_cochain_complex.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction_tensor_law
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.canonical_derived_picard_slice_data

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

variable [hSlice : ∀ U : C, Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ (U : C) (V : Over U), HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ (U : C) (V : Over U), ((J.over U).over V).WEqualsLocallyBijective (Type w)]


/-- Four composable arrows: two ways of grouping them. -/
theorem canonicalSliceScalarNormalizationAssoc4
    {P : Type*} [Category* P] {x y z w v : P}
    (f1 : x ⟶ y) (f2 : y ⟶ z) (f3 : z ⟶ w) (f4 : w ⟶ v) :
    ((f1 ≫ f2) ≫ f3 ≫ f4) = f1 ≫ f2 ≫ f3 ≫ f4 := by
  simp only [Category.assoc]

private theorem canonicalSliceScalarNormalizationCoreEq
    {Shb ShUb ModOb ModUb : Type*} [Category* Shb] [Category* ShUb] [Category* ModOb] [Category* ModUb]
    [HasZeroMorphisms Shb] [HasZeroMorphisms ShUb] [HasZeroMorphisms ModOb] [HasZeroMorphisms ModUb]
    {FF0 : CochainComplex ModOb ℤ ⥤ CochainComplex Shb ℤ}
    {T : CochainComplex Shb ℤ ⥤ Arrow Shb}
    {pullF : Shb ⥤ ShUb} {R : CochainComplex Shb ℤ ⥤ CochainComplex ShUb ℤ}
    {TU : CochainComplex ShUb ℤ ⥤ Arrow ShUb}
    {FF : CochainComplex ModOb ℤ ⥤ CochainComplex ShUb ℤ}
    {K : CochainComplex ModOb ℤ} {g0 : Arrow Shb} {a2 : Arrow ShUb}
    (dinv : T.obj (FF0.obj K) ⟶ g0)
    (trunc0hom : pullF.mapArrow.obj g0 ⟶ a2)
    (c : a2 ⟶ TU.obj (FF.obj K))
    (e : pullF.mapArrow.obj (T.obj (FF0.obj K)) ⟶ TU.obj ((FF0 ⋙ R).obj K))
    (ε : (FF0 ⋙ R) ≅ FF) (w : FF ≅ FF)
    (α γ' : ((FF0 ⋙ T) ⋙ pullF.mapArrow) ≅ (FF ⋙ TU))
    (βaut : (FF ⋙ TU) ≅ (FF ⋙ TU)) (hβ : βaut = α.symm ≪≫ γ')
    (hα : HEq (α.hom.app K) (pullF.mapArrow.map dinv ≫ trunc0hom ≫ c))
    (hγ : HEq (γ'.hom.app K) (e ≫ TU.map (ε.hom.app K)))
    (hw : HEq (TU.map (w.hom.app K)) (βaut.hom.app K)) :
    pullF.mapArrow.map dinv ≫ trunc0hom ≫ c ≫ TU.map (w.hom.app K ≫ ε.inv.app K) = e := by
  have hα' : α.hom.app K = pullF.mapArrow.map dinv ≫ trunc0hom ≫ c := eq_of_heq hα
  have hγ' : γ'.hom.app K = e ≫ TU.map (ε.hom.app K) := eq_of_heq hγ
  have hw' : TU.map (w.hom.app K) = α.inv.app K ≫ γ'.hom.app K := by
    have h := eq_of_heq hw
    rw [hβ] at h
    exact h
  have hεTU : TU.map (ε.hom.app K) ≫ TU.map (ε.inv.app K) = 𝟙 _ :=
    (TU.map_comp _ _).symm.trans
      ((congrArg TU.map (Iso.hom_inv_id_app ε K)).trans (TU.map_id _))
  calc pullF.mapArrow.map dinv ≫ trunc0hom ≫ c ≫ TU.map (w.hom.app K ≫ ε.inv.app K)
      = (pullF.mapArrow.map dinv ≫ trunc0hom ≫ c) ≫ TU.map (w.hom.app K ≫ ε.inv.app K) := by
        simp only [Category.assoc]
    _ = (pullF.mapArrow.map dinv ≫ trunc0hom ≫ c) ≫
          (TU.map (w.hom.app K) ≫ TU.map (ε.inv.app K)) := by
        rw [Functor.map_comp]
    _ = (pullF.mapArrow.map dinv ≫ trunc0hom ≫ c) ≫
          ((α.inv.app K ≫ γ'.hom.app K) ≫ TU.map (ε.inv.app K)) := by
        rw [hw']
    _ = α.hom.app K ≫ α.inv.app K ≫ γ'.hom.app K ≫ TU.map (ε.inv.app K) := by
        rw [← hα']; simp only [Category.assoc]
    _ = γ'.hom.app K ≫ TU.map (ε.inv.app K) := Iso.hom_inv_id_app_assoc α K _
    _ = e := by rw [hγ', Category.assoc, hεTU, Category.comp_id]

private theorem canonicalSliceScalarNormalizationAuxCoreSetup :
    ∀ (FD : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
        (fun _ => by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj)
      (O : Sheaf J RingCat.{w}) (hM : Abelian (SheafOfModules.{w} O)),
        letI := hM
        letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
        ∀ (D : DerivedPicardScalarData J O FD) (U : C)
          (hMU : Abelian (SheafOfModules.{w} (O.over U))),
          letI := hMU
          letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
          ∀ (FUd : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram (J.over U))
              (fun _ => by
                change (PicardStackDiagram.ofArrow (J.over U) _).Transition
                exact @quotientPicardRestriction _ _ (J.over U) _ _ _)
              (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj)
            (DU : DerivedPicardScalarData (J.over U) (O.over U) FUd)
            (hR : @Functor.PreservesZeroMorphisms _ _ _ _
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
                (SheafOfModules.overFunctor O U)),
      letI := D.forgetZero
      letI := DU.forgetZero
      letI := hR
      letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
      letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
      letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
      letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
      let FF0 : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
          @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ :=
        (SheafOfModules.toSheaf O).mapHomologicalComplex (.up ℤ)
      let FF : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
          @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ :=
        (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
          (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)
      let T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf J AddCommGrpCat.{w}) :=
        transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
      let TU : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
        @transportedGoodTruncationArrow _ _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) _ _
      ∀ (trunc0 : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive;
          goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (SheafOfModules.toSheaf O).mapArrow) ⋙
            (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
          (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
            ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive;
              goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙
              (SheafOfModules.toSheaf (O.over U)).mapArrow))),
      ∃ (eTrunc : T ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
          overPullbackCochainComplex J U AddCommGrpCat.{w} ⋙ TU)
        (ε : (FF0 ⋙ overPullbackCochainComplex J U AddCommGrpCat.{w}) ≅ FF)
        (α : ((FF0 ⋙ T) ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow) ≅ (FF ⋙ TU))
        (γ' : ((FF0 ⋙ T) ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow) ≅ (FF ⋙ TU))
        (βaut : (FF ⋙ TU) ≅ (FF ⋙ TU))
        (w : FF ≅ FF),
        eTrunc = overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U ∧
        γ' = Functor.associator FF0 T (J.overPullback AddCommGrpCat.{w} U).mapArrow ≪≫
          Functor.isoWhiskerLeft FF0 eTrunc ≪≫
          (Functor.associator FF0 (overPullbackCochainComplex J U AddCommGrpCat.{w}) TU).symm ≪≫
          Functor.isoWhiskerRight ε TU ∧
        α = (Functor.isoWhiskerRight D.truncation _).symm ≪≫ trunc0 ≪≫
          Functor.isoWhiskerLeft ((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ))
            DU.truncation ≪≫
          (Functor.associator _ _ _).symm ∧
        βaut = α.symm ≪≫ γ' ∧
        (∀ K, TU.map (w.hom.app K) = βaut.hom.app K) := by
  dsimp only
  intro FD O hM D U hMU FUd DU hR trunc0
  letI : Abelian (SheafOfModules.{w} O) := hM
  letI : HasDerivedCategory (SheafOfModules.{w} O) := HasDerivedCategory.standard _
  letI : Abelian (SheafOfModules.{w} (O.over U)) := hMU
  letI : HasDerivedCategory (SheafOfModules.{w} (O.over U)) := HasDerivedCategory.standard _
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  letI := D.forgetZero
  letI := hR
  letI := DU.forgetZero
  let FF0 : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
      CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ :=
    (SheafOfModules.toSheaf O).mapHomologicalComplex (.up ℤ)
  let FF : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
      CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ :=
    (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
      (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)
  let T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
      Arrow (Sheaf J AddCommGrpCat.{w}) :=
    transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
  let TU : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ ⥤
      Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @transportedGoodTruncationArrow _ _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) _ _
  let eTrunc : T ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
      overPullbackCochainComplex J U AddCommGrpCat.{w} ⋙ TU :=
    overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U
  have heTruncdef : eTrunc = overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U := rfl
  have hZeroPull : @Functor.PreservesZeroMorphisms _ _ _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive)
      (J.overPullback AddCommGrpCat.{w} U) := by
    have h0 : (J.overPullback AddCommGrpCat.{w} U).PreservesZeroMorphisms := inferInstance
    have hz1 : (inferInstance : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w})) =
        @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive := Subsingleton.elim _ _
    have hz2 : (inferInstance : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w})) =
        @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive := Subsingleton.elim _ _
    exact cast (congrArg₂ (fun z1 z2 => @Functor.PreservesZeroMorphisms _ _ _ _ z1 z2
      (J.overPullback AddCommGrpCat.{w} U)) hz1 hz2) h0
  have hFun : FF0 ⋙ overPullbackCochainComplex J U AddCommGrpCat.{w} = FF := by
    rw [overPullbackCochainComplex_eq_mapHomologicalComplex J U AddCommGrpCat.{w} hZeroPull]
    rfl
  let ε : (FF0 ⋙ overPullbackCochainComplex J U AddCommGrpCat.{w}) ≅ FF := eqToIso hFun
  let α : ((FF0 ⋙ T) ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow) ≅ (FF ⋙ TU) :=
    (Functor.isoWhiskerRight D.truncation _).symm ≪≫ trunc0 ≪≫
      Functor.isoWhiskerLeft ((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ))
        DU.truncation ≪≫
      (Functor.associator _ _ _).symm
  have hαdef : α = (Functor.isoWhiskerRight D.truncation _).symm ≪≫ trunc0 ≪≫
      Functor.isoWhiskerLeft ((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ))
        DU.truncation ≪≫
      (Functor.associator _ _ _).symm := rfl
  let γ' : ((FF0 ⋙ T) ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow) ≅ (FF ⋙ TU) :=
    Functor.associator FF0 T (J.overPullback AddCommGrpCat.{w} U).mapArrow ≪≫
      Functor.isoWhiskerLeft FF0 eTrunc ≪≫
      (Functor.associator FF0 (overPullbackCochainComplex J U AddCommGrpCat.{w}) TU).symm ≪≫
      Functor.isoWhiskerRight ε TU
  have hγ'def : γ' = Functor.associator FF0 T (J.overPullback AddCommGrpCat.{w} U).mapArrow ≪≫
      Functor.isoWhiskerLeft FF0 eTrunc ≪≫
      (Functor.associator FF0 (overPullbackCochainComplex J U AddCommGrpCat.{w}) TU).symm ≪≫
      Functor.isoWhiskerRight ε TU := rfl
  let βaut : (FF ⋙ TU) ≅ (FF ⋙ TU) := α.symm ≪≫ γ'
  obtain ⟨w, hw⟩ := canonicalSliceScalarNormalizationLift J O U hR DU.forgetZero βaut
  exact ⟨eTrunc, ε, α, γ', βaut, w, heTruncdef, hγ'def, hαdef, rfl, hw⟩

private theorem canonicalSliceScalarNormalizationHαAux :
    ∀ (FD : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
        (fun _ => by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj)
      (O : Sheaf J RingCat.{w}) (hM : Abelian (SheafOfModules.{w} O)),
        letI := hM
        letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
        ∀ (D : DerivedPicardScalarData J O FD) (U : C)
          (hMU : Abelian (SheafOfModules.{w} (O.over U))),
          letI := hMU
          letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
          ∀ (FUd : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram (J.over U))
              (fun _ => by
                change (PicardStackDiagram.ofArrow (J.over U) _).Transition
                exact @quotientPicardRestriction _ _ (J.over U) _ _ _)
              (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj)
            (DU : DerivedPicardScalarData (J.over U) (O.over U) FUd)
            (hR : @Functor.PreservesZeroMorphisms _ _ _ _
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
                (SheafOfModules.overFunctor O U)),
      letI := D.forgetZero
      letI := DU.forgetZero
      letI := hR
      letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
      letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
      letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
      letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
      let FF0 : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
          @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ :=
        (SheafOfModules.toSheaf O).mapHomologicalComplex (.up ℤ)
      let FF : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
          @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ :=
        (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
          (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)
      let T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf J AddCommGrpCat.{w}) :=
        transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
      let TU : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
        @transportedGoodTruncationArrow _ _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) _ _
        ∀ (trunc0 : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive;
          goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (SheafOfModules.toSheaf O).mapArrow) ⋙
            (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
          (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
            ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive;
              goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙
              (SheafOfModules.toSheaf (O.over U)).mapArrow)))
        (α : ((FF0 ⋙ T) ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow) ≅ (FF ⋙ TU))
        (hαdef : α = (Functor.isoWhiskerRight D.truncation _).symm ≪≫ trunc0 ≪≫
          Functor.isoWhiskerLeft ((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ))
            DU.truncation ≪≫
          (Functor.associator _ _ _).symm),
    ∀ K : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _,
      HEq (α.hom.app K)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map (D.truncation.inv.app K) ≫
          trunc0.hom.app K ≫
          DU.truncation.hom.app (((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ)).obj K)) := by
  dsimp only
  intro FD O hM D U hMU FUd DU hR trunc0 α hαdef K
  simp only [hαdef, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Functor.isoWhiskerRight_inv, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_inv_app, NatTrans.comp_app, Category.comp_id]
  exact HEq.rfl

private theorem canonicalSliceScalarNormalizationHγAux :
    ∀ (FD : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
        (fun _ => by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj)
      (O : Sheaf J RingCat.{w}) (hM : Abelian (SheafOfModules.{w} O)),
        letI := hM
        letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
        ∀ (D : DerivedPicardScalarData J O FD) (U : C)
          (hMU : Abelian (SheafOfModules.{w} (O.over U))),
          letI := hMU
          letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
          ∀ (FUd : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram (J.over U))
              (fun _ => by
                change (PicardStackDiagram.ofArrow (J.over U) _).Transition
                exact @quotientPicardRestriction _ _ (J.over U) _ _ _)
              (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj)
            (DU : DerivedPicardScalarData (J.over U) (O.over U) FUd)
            (hR : @Functor.PreservesZeroMorphisms _ _ _ _
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
                (SheafOfModules.overFunctor O U)),
      letI := D.forgetZero
      letI := DU.forgetZero
      letI := hR
      letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
      letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
      letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
      letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
      let FF0 : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
          @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ :=
        (SheafOfModules.toSheaf O).mapHomologicalComplex (.up ℤ)
      let FF : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
          @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ :=
        (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
          (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)
      let T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf J AddCommGrpCat.{w}) :=
        transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
      let TU : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
        @transportedGoodTruncationArrow _ _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) _ _
      ∀ (eTrunc : T ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
          overPullbackCochainComplex J U AddCommGrpCat.{w} ⋙ TU)
        (ε : (FF0 ⋙ overPullbackCochainComplex J U AddCommGrpCat.{w}) ≅ FF)
        (γ' : ((FF0 ⋙ T) ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow) ≅ (FF ⋙ TU))
        (heTruncdef : eTrunc = overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U)
        (hγ'def : γ' = Functor.associator FF0 T (J.overPullback AddCommGrpCat.{w} U).mapArrow ≪≫
          Functor.isoWhiskerLeft FF0 eTrunc ≪≫
          (Functor.associator FF0 (overPullbackCochainComplex J U AddCommGrpCat.{w}) TU).symm ≪≫
          Functor.isoWhiskerRight ε TU),
    ∀ K : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _,
      HEq (γ'.hom.app K)
        ((overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U).hom.app (FF0.obj K) ≫
          TU.map (ε.hom.app K)) := by
  dsimp only
  intro FD O hM D U hMU FUd DU hR eTrunc ε γ' heTruncdef hγ'def K
  simp only [hγ'def, heTruncdef, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app, NatTrans.comp_app, Category.id_comp, Category.comp_id]
  exact HEq.rfl


private theorem canonicalSliceScalarNormalizationCoreStep :
    ∀ (O : Sheaf J RingCat.{w}) (hM : Abelian (SheafOfModules.{w} O)),
        letI := hM
        letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
        ∀ (U : C) (hMU : Abelian (SheafOfModules.{w} (O.over U))),
          letI := hMU
          letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
          ∀ (hD0 : @Functor.PreservesZeroMorphisms _ _ _ _
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
              (SheafOfModules.toSheaf O))
            (hR : @Functor.PreservesZeroMorphisms _ _ _ _
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
              (SheafOfModules.overFunctor O U))
            (hDU0 : @Functor.PreservesZeroMorphisms _ _ _ _
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
              (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive)
              (SheafOfModules.toSheaf (O.over U))),
      letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
      letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
      letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
      letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
      let FF0 : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
          @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ :=
        (letI : (SheafOfModules.toSheaf O).PreservesZeroMorphisms := hD0; (SheafOfModules.toSheaf O).mapHomologicalComplex (.up ℤ))
      let FF : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
          @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ :=
        (letI : (SheafOfModules.overFunctor O U).PreservesZeroMorphisms := hR; (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ)) ⋙
          (letI : (SheafOfModules.toSheaf (O.over U)).PreservesZeroMorphisms := hDU0; (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ))
      let T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf J AddCommGrpCat.{w}) :=
        transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
      let TU : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
        @transportedGoodTruncationArrow _ _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) _ _
      ∀ (ε : (FF0 ⋙ overPullbackCochainComplex J U AddCommGrpCat.{w}) ≅ FF)
        (w : FF ≅ FF)
        (α γ' : ((FF0 ⋙ T) ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow) ≅ (FF ⋙ TU))
        (βaut : (FF ⋙ TU) ≅ (FF ⋙ TU)) (hβ : βaut = α.symm ≪≫ γ'),
      ∀ (K : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _)
        (g0 : Arrow (Sheaf J AddCommGrpCat.{w})) (a2 : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
        (dinv : T.obj (FF0.obj K) ⟶ g0) (trunc0hom : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj g0 ⟶ a2)
        (c : a2 ⟶ TU.obj (FF.obj K))
        (e : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (T.obj (FF0.obj K)) ⟶ TU.obj ((FF0 ⋙ overPullbackCochainComplex J U AddCommGrpCat.{w}).obj K))
        (hα : HEq (α.hom.app K) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map dinv ≫ trunc0hom ≫ c))
        (hγ : HEq (γ'.hom.app K) (e ≫ TU.map (ε.hom.app K)))
        (hw : HEq (TU.map (w.hom.app K)) (βaut.hom.app K)),
        (J.overPullback AddCommGrpCat.{w} U).mapArrow.map dinv ≫ trunc0hom ≫ c ≫ TU.map (w.hom.app K ≫ ε.inv.app K) = e := by
  dsimp only
  intro O hM U hMU hD0 hR hDU0 ε w α γ' βaut hβ K g0 a2 dinv trunc0hom c e hα hγ hw
  letI : Abelian (SheafOfModules.{w} O) := hM
  letI : HasDerivedCategory (SheafOfModules.{w} O) := HasDerivedCategory.standard _
  letI : Abelian (SheafOfModules.{w} (O.over U)) := hMU
  letI : HasDerivedCategory (SheafOfModules.{w} (O.over U)) := HasDerivedCategory.standard _
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  letI := hD0
  letI := hR
  letI := hDU0
  let FF0 : CochainComplex (SheafOfModules.{w} O) ℤ ⥤ CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ :=
    (SheafOfModules.toSheaf O).mapHomologicalComplex (.up ℤ)
  let FF : CochainComplex (SheafOfModules.{w} O) ℤ ⥤ CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ :=
    (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙ (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)
  let T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf J AddCommGrpCat.{w}) :=
    transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
  let TU : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @transportedGoodTruncationArrow _ _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) _ _
  exact canonicalSliceScalarNormalizationCoreEq (Shb := Sheaf J AddCommGrpCat.{w}) (ShUb := Sheaf (J.over U) AddCommGrpCat.{w}) (ModOb := SheafOfModules.{w} O) (ModUb := SheafOfModules.{w} (O.over U)) (FF0 := FF0) (T := T) (pullF := J.overPullback AddCommGrpCat.{w} U) (R := overPullbackCochainComplex J U AddCommGrpCat.{w}) (TU := TU) (FF := FF) (K := K) (g0 := g0) (a2 := a2) dinv trunc0hom c e ε w α γ' βaut hβ hα hγ hw


private theorem canonicalSliceScalarNormalizationAuxCoreFinal2 :
    ∀ (FD : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
        (fun _ => by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj)
      (O : Sheaf J RingCat.{w}) (hM : Abelian (SheafOfModules.{w} O)),
        letI := hM
        letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
        ∀ (D : DerivedPicardScalarData J O FD) (U : C)
          (hMU : Abelian (SheafOfModules.{w} (O.over U))),
          letI := hMU
          letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
          ∀ (FUd : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram (J.over U))
              (fun _ => by
                change (PicardStackDiagram.ofArrow (J.over U) _).Transition
                exact @quotientPicardRestriction _ _ (J.over U) _ _ _)
              (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj)
            (DU : DerivedPicardScalarData (J.over U) (O.over U) FUd)
            (hR : @Functor.PreservesZeroMorphisms _ _ _ _
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
                (SheafOfModules.overFunctor O U)),
      letI := D.forgetZero
      letI := DU.forgetZero
      letI := hR
      letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
      letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
      letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
      letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
      let FF0 : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
          @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ :=
        (SheafOfModules.toSheaf O).mapHomologicalComplex (.up ℤ)
      let FF : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
          @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ :=
        (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
          (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)
      let T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf J AddCommGrpCat.{w}) :=
        transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
      let TU : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
        @transportedGoodTruncationArrow _ _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) _ _
        ∀ (trunc0 : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive;
          goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (SheafOfModules.toSheaf O).mapArrow) ⋙
            (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
          (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
            ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive;
              goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙
              (SheafOfModules.toSheaf (O.over U)).mapArrow)))
        (eTrunc : T ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
          overPullbackCochainComplex J U AddCommGrpCat.{w} ⋙ TU)
        (ε : (FF0 ⋙ overPullbackCochainComplex J U AddCommGrpCat.{w}) ≅ FF)
        (γ' : ((FF0 ⋙ T) ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow) ≅ (FF ⋙ TU))
        (heTruncdef : eTrunc = overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U)
        (hγ'def : γ' = Functor.associator FF0 T (J.overPullback AddCommGrpCat.{w} U).mapArrow ≪≫
          Functor.isoWhiskerLeft FF0 eTrunc ≪≫
          (Functor.associator FF0 (overPullbackCochainComplex J U AddCommGrpCat.{w}) TU).symm ≪≫
          Functor.isoWhiskerRight ε TU)
        (α : ((FF0 ⋙ T) ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow) ≅ (FF ⋙ TU))
        (hαdef : α = (Functor.isoWhiskerRight D.truncation _).symm ≪≫ trunc0 ≪≫
          Functor.isoWhiskerLeft ((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ))
            DU.truncation ≪≫
          (Functor.associator _ _ _).symm)
        (βaut : (FF ⋙ TU) ≅ (FF ⋙ TU))
        (hβ : βaut = α.symm ≪≫ γ')
        (w : FF ≅ FF)
        (hw : ∀ K, TU.map (w.hom.app K) = βaut.hom.app K),
    ∀ K : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _,
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map (D.truncation.inv.app K) ≫
          trunc0.hom.app K) ≫
          DU.truncation.hom.app (((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ)).obj K) ≫
          TU.map ((ε ≪≫ w.symm).inv.app K) =
        (overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U).hom.app (FF0.obj K) := by
  dsimp only
  intro FD O hM D U hMU FUd DU hR trunc0 eTrunc ε γ' heTruncdef hγ'def α hαdef βaut hβ w hw K
  letI : Abelian (SheafOfModules.{w} O) := hM
  letI : HasDerivedCategory (SheafOfModules.{w} O) := HasDerivedCategory.standard _
  letI : Abelian (SheafOfModules.{w} (O.over U)) := hMU
  letI : HasDerivedCategory (SheafOfModules.{w} (O.over U)) := HasDerivedCategory.standard _
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  letI := D.forgetZero
  letI := hR
  letI := DU.forgetZero
  let FF0 : CochainComplex (SheafOfModules.{w} O) ℤ ⥤ CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ :=
    (SheafOfModules.toSheaf O).mapHomologicalComplex (.up ℤ)
  let FF : CochainComplex (SheafOfModules.{w} O) ℤ ⥤ CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) ℤ :=
    (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙ (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ)
  let T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf J AddCommGrpCat.{w}) :=
    transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
  let TU : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) ℤ _ _ ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @transportedGoodTruncationArrow _ _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) _ _
  exact canonicalSliceScalarNormalizationCoreStep J O hM U hMU D.forgetZero hR DU.forgetZero ε w α γ' βaut hβ K
    (((letI : HasZeroMorphisms (SheafOfModules.{w} O) := @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive; goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (SheafOfModules.toSheaf O).mapArrow).obj K)
    (((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙ (letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) := @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive; goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙ (SheafOfModules.toSheaf (O.over U)).mapArrow).obj K)
    (D.truncation.inv.app K) (trunc0.hom.app K) (DU.truncation.hom.app (((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ)).obj K))
    ((overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U).hom.app (FF0.obj K))
    (canonicalSliceScalarNormalizationHαAux J FD O hM D U hMU FUd DU hR trunc0 α hαdef K)
    (canonicalSliceScalarNormalizationHγAux J FD O hM D U hMU FUd DU hR eTrunc ε γ' heTruncdef hγ'def K)
    (hw K).heq


/-- The canonical truncation comparison of the restricted module complexes, corrected by the
comparisons of the two scalar data, is the canonical truncation comparison of abelian sheaves. -/
theorem canonicalSliceScalarNormalizationAuxCore :
    ∀ (FD : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
        (fun _ => by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj)
      (O : Sheaf J RingCat.{w}) (hM : Abelian (SheafOfModules.{w} O)),
        letI := hM
        letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
        ∀ (D : DerivedPicardScalarData J O FD) (U : C)
          (hMU : Abelian (SheafOfModules.{w} (O.over U))),
          letI := hMU
          letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
          ∀ (FUd : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram (J.over U))
              (fun _ => by
                change (PicardStackDiagram.ofArrow (J.over U) _).Transition
                exact @quotientPicardRestriction _ _ (J.over U) _ _ _)
              (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj)
            (DU : DerivedPicardScalarData (J.over U) (O.over U) FUd)
            (hR : @Functor.PreservesZeroMorphisms _ _ _ _
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
                (SheafOfModules.overFunctor O U)),
      letI := D.forgetZero
      letI := DU.forgetZero
      letI := hR
      letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
      letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
      letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
      letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
      let FF0 : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
          @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ :=
        (SheafOfModules.toSheaf O).mapHomologicalComplex (.up ℤ)
      ∃ (trunc0 : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive;
          goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (SheafOfModules.toSheaf O).mapArrow) ⋙
            (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
          (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
            ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive;
              goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙
              (SheafOfModules.toSheaf (O.over U)).mapArrow)))
        (changeComplex : FF0 ⋙ overPullbackCochainComplex J U AddCommGrpCat.{w} ≅
          (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
            (SheafOfModules.toSheaf (O.over U)).mapHomologicalComplex (.up ℤ))
        (truncMod : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
            goodTruncationArrow (SheafOfModules.{w} O)) ⋙
              (SheafOfModules.overFunctor O U).mapArrow) ≅
          (letI : (SheafOfModules.overFunctor O U).PreservesZeroMorphisms := hR; (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ)) ⋙
            ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
              goodTruncationArrow (SheafOfModules.{w} (O.over U))))))
        (hagree : ∀ (K : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _) (V : Over U),
          let dK := (letI : HasZeroMorphisms (SheafOfModules.{w} O) := @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive; goodTruncationArrow (SheafOfModules.{w} O)).obj K
          let dKU := (letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) := @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive; goodTruncationArrow (SheafOfModules.{w} (O.over U))).obj (((letI : (SheafOfModules.overFunctor O U).PreservesZeroMorphisms := hR; (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ))).obj K)
          (∀ m : dK.left.val.obj (op V.left), ((trunc0.hom.app K).left.hom.app (op V)).hom m = (show dKU.left.val.obj (op V) from ((truncMod.hom.app K).left.val.app (op V) m))) ∧
          (∀ m : dK.right.val.obj (op V.left), ((trunc0.hom.app K).right.hom.app (op V)).hom m = (show dKU.right.val.obj (op V) from ((truncMod.hom.app K).right.val.app (op V) m)))),
        ∀ K : @CochainComplex (SheafOfModules.{w} O) _ (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _,
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map (D.truncation.inv.app K) ≫
            trunc0.hom.app K) ≫
            DU.truncation.hom.app (((SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ)).obj K) ≫
            (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive)).map (changeComplex.inv.app K) =
          (overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U).hom.app (FF0.obj K) := by
  dsimp only
  intro FD O hM D U hMU FUd DU hR
  letI : Abelian (SheafOfModules.{w} O) := hM
  letI : HasDerivedCategory (SheafOfModules.{w} O) := HasDerivedCategory.standard _
  letI : Abelian (SheafOfModules.{w} (O.over U)) := hMU
  letI : HasDerivedCategory (SheafOfModules.{w} (O.over U)) := HasDerivedCategory.standard _
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  obtain ⟨trunc0, truncMod0, hagree⟩ := moduleRestrictionTruncationComparison J O U hR
  letI := D.forgetZero
  letI := hR
  letI := DU.forgetZero
  obtain ⟨eTrunc, ε, α, γ', βaut, w, heTruncdef, hγ'def, hαdef, hβ, hw⟩ := canonicalSliceScalarNormalizationAuxCoreSetup J FD O hM D U hMU FUd DU hR trunc0
  exact ⟨trunc0, ε ≪≫ w.symm, truncMod0, hagree, canonicalSliceScalarNormalizationAuxCoreFinal2 J FD O hM D U hMU FUd DU hR trunc0 eTrunc ε γ' heTruncdef hγ'def α hαdef βaut hβ w hw⟩

end AbelianSheaves

end HodgeAtoms.Stack
