module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_chain_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_extension
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_restriction_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law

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

/-- A derived Picard slice datum is normalized against scalar comparison data
and the given zero-preserving restriction, change-of-complex isomorphism and
truncation isomorphism when the truncation isomorphism comes from a truncation
isomorphism of `O|_{C/U}`-modules (same maps on sections) and, for every module
complex, its comparison at the underlying abelian complex is the composite of a
braided slice transport satisfying the contracted-product section tensorator
law with the chosen additive quotient pushforward along the arrow
comparison built from these. The three comparisons are fixed: the condition
cannot hold for all of them at once, since negating a change-of-complex
isomorphism negates the composite. This is an `abbrev` so that the predicate
unfolds definitionally where it is used. -/
@[blueprint "derived_picard_scalar_slice_normalized_data"]
abbrev DerivedPicardScalarData.IsNormalizedSliceData
    {F : PicardStackDiagram.LocalizedMaps H₀ h₀
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (D : DerivedPicardScalarData J O (@F))
    (b : DerivedPicardSliceData J U (@F))
    (DU : DerivedPicardScalarData (J.over U) (O.over U) (@b.map))
    (hR : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (SheafOfModules.overFunctor O U))
    (changeComplex :
      letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
      letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
      letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
        @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
      letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
        @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
      CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero) ⋙
          restrictComplexes[J, U, AddCommGrpCat.{w}] ≅
        CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)),
            DU.forgetZero))
    (truncation :
      letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
      letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
      letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
        @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
      letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
        @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
      (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive;
          goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (W).mapArrow) ⋙
            (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
          CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive;
              goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙
              (SheafOfModules.toSheaf (O.over U)).mapArrow))) : Prop :=
    letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
    letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
    letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
    letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    (∃ truncationMod : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive;
          goodTruncationArrow (SheafOfModules.{w} O)) ⋙
            (SheafOfModules.overFunctor O U).mapArrow) ≅
        CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive;
            goodTruncationArrow (SheafOfModules.{w} (O.over U))))),
      ∀ (K : @CochainComplex (SheafOfModules.{w} O) _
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
              ((truncationMod.hom.app K).right.val.app (op V) m)))) ∧
    (∀ K : @CochainComplex (SheafOfModules.{w} O) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _,
    ∃ ηcan : ((PicardStackDiagram.ofArrow J
            ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
              ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K))).reindex
            (Over.forget U).op).Hom
          (PicardStackDiagram.ofArrow (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
              ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
                ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K))))
          (PicardStackDiagram.reindexTransition (Over.forget U).op
            (quotientPicardRestriction J
              ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
                ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K))))
          (quotientPicardRestriction (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
              ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
                ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K)))),
      quotientPicardSliceTensorLaw J U
        ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
          ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K)) ηcan ∧
      HEq (b.comparison
            ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K))
        (ηcan.comp (additiveQuotientPushforward (J.over U)
          (d := (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
            ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
              ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K)))
          (e := (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)).obj
            ((restrictComplexes[J, U, AddCommGrpCat.{w}]).obj
              ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K)))
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map (D.truncation.inv.app K) ≫
            truncation.hom.app K ≫
            DU.truncation.hom.app
              ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K) ≫
            (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)).map
              (changeComplex.inv.app K)))))

end Slice

end ScalarData

end HodgeAtoms.Stack
