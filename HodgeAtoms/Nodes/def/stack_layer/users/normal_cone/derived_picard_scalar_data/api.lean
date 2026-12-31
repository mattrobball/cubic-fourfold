module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data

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

set_option quotPrecheck false in
local notation "CategoryTheory.Functor.mapHomologicalComplex(" F ", " hF ")" =>
  (show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
    (letI : (F).PreservesZeroMorphisms := hF
     CategoryTheory.Functor.mapHomologicalComplex (F) (.up ℤ)))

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
local notation "W" => SheafOfModules.toSheaf O

section Slice

variable (U : C)
  [Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  [hMU : Abelian (SheafOfModules.{w} (O.over U))]
  [HasDerivedCategory (SheafOfModules.{w} (O.over U))]

set_option quotPrecheck false in
local notation "restrictComplexes[" J' "," X "," A "]" =>
  HodgeAtoms.Stack.overPullbackCochainComplex J' X A

set_option quotPrecheck false in
local notation "k" => (Over.forget U).op
local notation "kₛ" => Grothendieck.pre (scalarMonoids O.obj) k

theorem DerivedPicardScalarData.isCompatibleOnSlice_def
    {F : PicardStackDiagram.LocalizedMaps H₀ h₀
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (D : DerivedPicardScalarData J O (@F))
    (b : DerivedPicardSliceData J U (@F))
    (DU : DerivedPicardScalarData (J.over U) (O.over U) (@b.map)) :
    DerivedPicardScalarData.IsCompatibleOnSlice J O U (F := @F) D b DU =
      (letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
       letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
       letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
         @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
       letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
         @Preadditive.preadditiveHasZeroMorphisms _ _
           (inferInstance : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})).toPreadditive
       let R := SheafOfModules.overFunctor O U
       let Q := DerivedCategory.Q (C := SheafOfModules.{w} O)
       let QU := DerivedCategory.Q (C := SheafOfModules.{w} (O.over U))
       let WU := SheafOfModules.toSheaf (O.over U)
       let A := J.overPullback AddCommGrpCat.{w} U
       let T := (letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
           @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
         goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (W).mapArrow
       let TU := (letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
           @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
         goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙ WU.mapArrow
       ∃ (hR : @Functor.PreservesZeroMorphisms _ _ _ _
           (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
           (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive) R)
         (RD : DerivedCategory (SheafOfModules.{w} O) ⥤ DerivedCategory (SheafOfModules.{w} (O.over U)))
         (e : Q ⋙ RD ≅ CategoryTheory.Functor.mapHomologicalComplex(R, hR) ⋙ QU)
         (changeComplex : CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero) ⋙
             restrictComplexes[J, U, AddCommGrpCat.{w}] ≅
           CategoryTheory.Functor.mapHomologicalComplex(R, hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex(WU, DU.forgetZero))
         (truncation : T ⋙ A.mapArrow ≅ CategoryTheory.Functor.mapHomologicalComplex(R, hR) ⋙ TU)
         (η : ∀ K, ((D.extension.diagram K).reindex kₛ).Hom
           (DU.extension.diagram ((CategoryTheory.Functor.mapHomologicalComplex(R, hR)).obj K))
           (PicardStackDiagram.reindexTransition kₛ (D.extension.transition K))
           (DU.extension.transition ((CategoryTheory.Functor.mapHomologicalComplex(R, hR)).obj K))),
         PicardStackDiagram.IsNaturalRestriction kₛ (CategoryTheory.Functor.mapHomologicalComplex(R, hR)) RD
           (Q := Q) (Q' := QU) e (H := D.extension.diagram) (H' := DU.extension.diagram)
           (h := D.extension.transition) (h' := DU.extension.transition)
           (@D.extension.map) (@DU.extension.map) η ∧
         ScalarPicardExtensionData.IsSliceFibrePresentation J O U
           (CategoryTheory.Functor.mapHomologicalComplex(R, hR))
           D.extension DU.extension truncation η ∧
         DerivedPicardScalarData.IsUnderlyingSliceSquare J O U (F := @F) D b DU hR changeComplex η) := by
  rfl

end Slice

end ScalarData

end HodgeAtoms.Stack
