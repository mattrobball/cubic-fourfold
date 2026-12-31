module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_chain_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_extension
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_restriction_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence

public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section ScalarData

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) [hM : Abelian (SheafOfModules.{w} O)]
  [HasDerivedCategory (SheafOfModules.{w} O)]

local notation "H₀" => derivedPicardDiagram J

set_option quotPrecheck false in
local notation "quotientTransition[" site ", " K "]" =>
  (show (derivedPicardDiagram site K).Transition from by
    change (PicardStackDiagram.ofArrow site _).Transition
    exact @quotientPicardRestriction _ _ site _ _ _)

set_option quotPrecheck false in
set_option hygiene false in
local notation "h₀" =>
  (fun K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ =>
    quotientTransition[J, K])

set_option quotPrecheck false in
local notation "CategoryTheory.Functor.mapHomologicalComplex(" F ", " hF ")" =>
  (show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
    (letI : (F).PreservesZeroMorphisms := hF
     CategoryTheory.Functor.mapHomologicalComplex (F) (.up ℤ)))

local notation "W" => SheafOfModules.toSheaf O

section Slice

variable (U : C)
  [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  [hMU : Abelian (SheafOfModules.{w} (O.over U))]
  [HasDerivedCategory (SheafOfModules.{w} (O.over U))]

set_option quotPrecheck false in
local notation "restrictComplexes[" J' "," X "," A "]" =>
  HodgeAtoms.Stack.overPullbackCochainComplex J' X A

/-- A truncation comparison after forgetting scalars that agrees on sections
with a module truncation comparison is linear over the restricted ring sheaf. -/
@[blueprint "derived_picard_scalar_slice_truncation_linear"]
theorem derivedPicard_scalarSliceTruncationLinear
    {F : PicardStackDiagram.LocalizedMaps H₀ h₀
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (D : DerivedPicardScalarData J O (@F))
    (b : DerivedPicardSliceData J U (@F))
    (DU : DerivedPicardScalarData (J.over U) (O.over U) (@b.map)) :
    letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
    letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
    letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
    letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    ∀ (hR : @Functor.PreservesZeroMorphisms _ _ _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
      (SheafOfModules.overFunctor O U))
      (truncation : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
          @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
        goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (W).mapArrow) ⋙
          (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
        CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
            goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙
            (SheafOfModules.toSheaf (O.over U)).mapArrow)))
      (truncationMod : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
          goodTruncationArrow (SheafOfModules.{w} O)) ⋙
            (SheafOfModules.overFunctor O U).mapArrow) ≅
        CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
            goodTruncationArrow (SheafOfModules.{w} (O.over U))))))
      (hcompat : ∀ (K : @CochainComplex (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _)
        (V : Over U),
        let dK := (letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
          goodTruncationArrow (SheafOfModules.{w} O)).obj K
        let dKU := (letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
          goodTruncationArrow (SheafOfModules.{w} (O.over U))).obj
            ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K)
        (∀ m : dK.left.val.obj (op V.left),
          ((truncation.hom.app K).left.hom.app (op V)).hom m =
            (show dKU.left.val.obj (op V) from
              ((truncationMod.hom.app K).left.val.app (op V) m))) ∧
        (∀ m : dK.right.val.obj (op V.left),
          ((truncation.hom.app K).right.hom.app (op V)).hom m =
            (show dKU.right.val.obj (op V) from
              ((truncationMod.hom.app K).right.val.app (op V) m)))),
    ∀ (K : @CochainComplex (SheafOfModules.{w} O) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _)
      (V : Over U) (s : O.obj.obj (op V.left)),
      let dK := (letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
          @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
        goodTruncationArrow (SheafOfModules.{w} O)).obj K
      let dKU := (letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
          @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
        goodTruncationArrow (SheafOfModules.{w} (O.over U))).obj
          ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K)
      (∀ m : dK.left.val.obj (op V.left),
        ((truncation.hom.app K).left.hom.app (op V)).hom (s • m) =
          (show (O.over U).obj.obj (op V) from s) •
            (show dKU.left.val.obj (op V) from
              ((truncation.hom.app K).left.hom.app (op V)).hom m)) ∧
      (∀ m : dK.right.val.obj (op V.left),
        ((truncation.hom.app K).right.hom.app (op V)).hom (s • m) =
          (show (O.over U).obj.obj (op V) from s) •
            (show dKU.right.val.obj (op V) from
              ((truncation.hom.app K).right.hom.app (op V)).hom m)) := by
  intro hR truncation truncationMod hcompat K V s
  refine ⟨fun m => ?_, fun m => ?_⟩
  · rw [(hcompat K V).1 (s • m), (hcompat K V).1 m]
    exact ((truncationMod.hom.app K).left.val.app (op V)).hom.map_smul
      (show (O.over U).obj.obj (op V) from s) m
  · rw [(hcompat K V).2 (s • m), (hcompat K V).2 m]
    exact ((truncationMod.hom.app K).right.val.app (op V)).hom.map_smul
      (show (O.over U).obj.obj (op V) from s) m

end Slice

end ScalarData

end HodgeAtoms.Stack
