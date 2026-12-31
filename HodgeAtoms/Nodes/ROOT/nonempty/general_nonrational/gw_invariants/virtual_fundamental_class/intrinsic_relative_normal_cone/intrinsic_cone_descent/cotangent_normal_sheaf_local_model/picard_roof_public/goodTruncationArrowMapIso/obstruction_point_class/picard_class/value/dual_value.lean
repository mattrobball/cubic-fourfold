module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.chart_map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.class_of_chosen_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.unit_dual_comparison

/-!
# The class in the derived Picard stack of a dual of a point with a given value
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Let `φ : A ⟶ L` and `e : P ⟶ A` be maps in the derived category, and let `y` be an object of the Picard stack of a
chosen complex representing the dual of the pullback of `L`. If every map which represents the tautological class of this
stack in the dual of `L` sends the class of `y` to `z`, then the class of the image of `y` in the derived Picard stack of
the dual of the pullback of `A` is sent by the dual of `e` to the image of `z` under the dual of `e ≫ φ`. -/
theorem derivedPicardStackClass_of_dual_value
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (v : Sheaf.RingedToposMorphism R T)
    [(Sheaf.modulePullback R T v).Additive]
    {P A L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))} (e : P ⟶ A) (φ : A ⟶ L)
    (Krep : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ)
    [HasSheafify K AddCommGrpCat.{w}] [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{w})] :
    letI := derived_monoidal_structure T
    letI := (derivedSheafMonoidalClosed T).some
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let forgetGlobal : SheafOfModules.{w} (ringCatSheaf T) ⥤ Sheaf K AddCommGrpCat.{w} :=
      SheafOfModules.toSheaf (ringCatSheaf T)
    let additiveComplex := (forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    let chosenDual : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    let dualComparison : chosenDual ≅ Dglobal.obj (op L) := by
      exact ((@ihom.adjunction _ _ _ pulledL
        ((derivedSheafMonoidalClosedData T).closed pulledL)).rightAdjointUniq
          (@ihom.adjunction _ _ _ pulledL
            ((derivedSheafMonoidalClosed T).some.closed pulledL))).app (𝟙_ _)
    let Dchosen : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙
        (@MonoidalClosed.internalHom _ _ _ (derivedSheafMonoidalClosedData T)).flip.obj (𝟙_ _)
    let pulledA := (Sheaf.ringedToposTotalLeftPullback R T v).obj A
    let dualComparisonA : Dchosen.obj (op A) ≅ Dglobal.obj (op A) := by
      exact ((@ihom.adjunction _ _ _ pulledA
        ((derivedSheafMonoidalClosedData T).closed pulledA)).rightAdjointUniq
          (@ihom.adjunction _ _ _ pulledA
            ((derivedSheafMonoidalClosed T).some.closed pulledA))).app (𝟙_ _)
    ∀ {Pic PicA : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
        {Dg : @CochainComplex (Sheaf K AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{w})).toPreadditive) ℤ _ _ → PicardStackDiagram Dᵒᵖ}
        {h : ∀ N, (Dg N).Transition}
        {maps : PicardStackDiagram.LocalizedMaps Dg h
          (DerivedCategory.Q (C := Sheaf K AddCommGrpCat.{w})).obj}
        {chain : ∀ {N N'}, (N ⟶ N') → (Dg N).Hom (Dg N') (h N) (h N')}
        (_ : IsDerivedPicardAssignment K
          (transportedGoodTruncationArrow (A := Sheaf K AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{w})).toPreadditive))
          DerivedCategory.Q Dg h (@maps) (@chain))
        {Dg' : @CochainComplex (Sheaf K AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{w})).toPreadditive) ℤ _ _ → PicardStackDiagram Dᵒᵖ}
        {h' : ∀ N, (Dg' N).Transition}
        {maps' : PicardStackDiagram.LocalizedMaps Dg' h'
          (DerivedCategory.Q (C := Sheaf K AddCommGrpCat.{w})).obj}
        {chain' : ∀ {N N'}, (N ⟶ N') → (Dg' N).Hom (Dg' N') (h' N) (h' N')}
        (_ : IsDerivedPicardAssignment K
          (transportedGoodTruncationArrow (A := Sheaf K AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{w})).toPreadditive))
          DerivedCategory.Q Dg' h' (@maps') (@chain'))
        (hP : Pic = (PicardStackDiagram.ofArrow K
          ((transportedGoodTruncationArrow (A := Sheaf K AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{w})).toPreadditive)).obj
              (DerivedCategory.Q.objPreimage (forgetGlobal.mapDerivedCategory.obj chosenDual)))).diagram)
        (hA : PicA = (PicardStackDiagram.ofArrow K
          ((transportedGoodTruncationArrow (A := Sheaf K AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{w})).toPreadditive)).obj
              (DerivedCategory.Q.objPreimage (forgetGlobal.mapDerivedCategory.obj (Dchosen.obj (op A)))))).diagram)
        (hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage chosenDual)
        (α : picardStackOfComplex K additiveComplex ⟶ Pic)
        (_ : HEq α (maps ((forgetGlobal.mapDerivedCategoryFactors.symm.app Krep) ≪≫
          forgetGlobal.mapDerivedCategory.mapIso
            (eqToIso (congrArg (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).obj hRep) ≪≫
              DerivedCategory.Q.objObjPreimageIso chosenDual) ≪≫
          (DerivedCategory.Q.objObjPreimageIso (forgetGlobal.mapDerivedCategory.obj chosenDual)).symm).hom).toStrongTrans)
        (α' : Pic ⟶ PicA)
        (_ : HEq α' (maps' ((DerivedCategory.Q.objObjPreimageIso (forgetGlobal.mapDerivedCategory.obj chosenDual)).hom ≫
          forgetGlobal.mapDerivedCategory.map (Dchosen.map φ.op) ≫
            (DerivedCategory.Q.objObjPreimageIso (forgetGlobal.mapDerivedCategory.obj (Dchosen.obj (op A)))).inv)).toStrongTrans)
        (W : D)
        (y : sliceQuotientObjects K ((goodTruncationArrow (Sheaf K AddCommGrpCat.{w})).obj additiveComplex).left
          ((goodTruncationArrow (Sheaf K AddCommGrpCat.{w})).obj additiveComplex).right
          ((goodTruncationArrow (Sheaf K AddCommGrpCat.{w})).obj additiveComplex).hom W)
        (z : ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).obj
          (forgetGlobal.mapDerivedCategory.obj (Dglobal.obj (op L)))).obj.obj (op W))
        (_ : ∀ (γ : cokernel ((goodTruncationArrow (Sheaf K AddCommGrpCat.{w})).obj additiveComplex).hom ⟶
              (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).obj
                (forgetGlobal.mapDerivedCategory.obj (Dglobal.obj (op L))))
            (h : Krep = (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage chosenDual),
          cokernel.π ((goodTruncationArrow (Sheaf K AddCommGrpCat.{w})).obj additiveComplex).hom ≫ γ =
            derivedCycleClass additiveComplex (kernel.ι (additiveComplex.d 1 2)) (kernel.condition _) ≫
              (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
                ((forgetGlobal.mapDerivedCategoryFactors.symm.app Krep).hom ≫ forgetGlobal.mapDerivedCategory.map
                  (eqToIso (congrArg (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).obj h) ≪≫
                    DerivedCategory.Q.objObjPreimageIso chosenDual ≪≫ dualComparison).hom) →
          quotientObjectValue γ W y = z),
        ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
            (forgetGlobal.mapDerivedCategory.map (dualComparisonA.hom ≫ Dglobal.map e.op))).hom.app (op W)
          (derivedPicardStackClass (forgetGlobal.mapDerivedCategory.obj (Dchosen.obj (op A))) hA W
            ((α'.app ⟨op W⟩).toFunctor.obj ((α.app ⟨op W⟩).toFunctor.obj y))) =
          ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
            (forgetGlobal.mapDerivedCategory.map (Dglobal.map (e ≫ φ).op))).hom.app (op W) z := by
  intro Dglobal forgetGlobal additiveComplex pulledL chosenDual dualComparison Dchosen pulledA dualComparisonA
    Pic PicA Dg h maps chain hAssign Dg' h' maps' chain' hAssign' hP hA hRep α hα α' hα' W y z hz
  letI := derived_monoidal_structure T
  exact derivedPicardStackClass_of_chosen_value hAssign hAssign' forgetGlobal.mapDerivedCategory Krep additiveComplex
    (forgetGlobal.mapDerivedCategoryFactors.symm.app Krep) hRep dualComparison
    (Dchosen.map φ.op) (dualComparisonA.hom ≫ Dglobal.map e.op) (Dglobal.map (e ≫ φ).op)
    (unitDualComparison_natural (derivedSheafMonoidalClosedData T) (derivedSheafMonoidalClosed T).some
      (Sheaf.ringedToposTotalLeftPullback R T v) e φ) hP hA α hα α' hα' W y z hz

end HodgeAtoms.Stack
