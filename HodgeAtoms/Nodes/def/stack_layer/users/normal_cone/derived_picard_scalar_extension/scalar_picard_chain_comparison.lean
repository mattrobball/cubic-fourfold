module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data

@[expose] public section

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

-- Read the arrow from the diagram so local zero instances for complex maps cannot change it.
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
set_option quotPrecheck false in
local notation "pure" => (multiplicativeScalarRestrictionSection O.obj).toFunctor

section Slice

variable (U : C)
  [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  [hMU : Abelian (SheafOfModules.{w} (O.over U))]
  [HasDerivedCategory (SheafOfModules.{w} (O.over U))]

-- The transports match the zero morphisms used by derived localization.
set_option quotPrecheck false in
local notation "restrictComplexes[" J' "," X "," A "]" =>
  HodgeAtoms.Stack.overPullbackCochainComplex J' X A

set_option quotPrecheck false in
local notation "pureU" => (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor
set_option quotPrecheck false in
local notation "k" => (Over.forget U).op
local notation "kₛ" => Grothendieck.pre (scalarMonoids O.obj) k

/-- The presentation and underlying-square conditions of scalar slice compatibility
together with naturality on the images of chain maps. -/
@[blueprint "scalar_picard_chain_comparison"]
def DerivedPicardScalarData.IsChainCompatibleOnSlice
    {F : PicardStackDiagram.LocalizedMaps H₀ h₀
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (D : DerivedPicardScalarData J O (@F))
    (b : DerivedPicardSliceData J U (@F))
    (DU : DerivedPicardScalarData (J.over U) (O.over U) (@b.map)) : Prop :=
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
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
    (∀ K, PicardStackDiagram.IsEquivalence (η K)) ∧
    (∀ {K L} (f : K ⟶ L),
      let Rcomplex := CategoryTheory.Functor.mapHomologicalComplex(R, hR)
      (((@D.extension.map K L (Q.map f)).reindex kₛ).comp (η L)).IsIsomorphic
        ((η K).comp (@DU.extension.map (Rcomplex.obj K) (Rcomplex.obj L)
          (QU.map (Rcomplex.map f))))) ∧
    ScalarPicardExtensionData.IsSliceFibrePresentation J O U
      (CategoryTheory.Functor.mapHomologicalComplex(R, hR))
      D.extension DU.extension truncation η ∧
    DerivedPicardScalarData.IsUnderlyingSliceSquare J O U (F := @F) D b DU hR changeComplex η

end Slice

end ScalarData

end HodgeAtoms.Stack
