module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_chain_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.module_restriction_truncation_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.over_pullback_cochain_complex.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SliceRestrictionColimits
import StacksFrontier.Algebra.Homology.StrictlyPerfectRestrictionOfLE
import TauCeti.CategoryTheory.Sites.Continuous
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.Additive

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

/-- The functor-level slice data for scalar comparisons: zero-preserving module
restriction, a derived restriction factoring localization, a change-of-complex
isomorphism, a module truncation isomorphism, and a truncation isomorphism
after forgetting scalars agreeing with it on sections. -/
@[blueprint "derived_picard_scalar_slice_restriction_data"]
theorem derivedPicard_scalarSliceRestrictionData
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
    Nonempty (Σ' (hR : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (SheafOfModules.overFunctor O U))
      (RD : DerivedCategory (SheafOfModules.{w} O) ⥤
        DerivedCategory (SheafOfModules.{w} (O.over U)))
      (e : (DerivedCategory.Q (C := SheafOfModules.{w} O)) ⋙ RD ≅
        CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          (DerivedCategory.Q (C := SheafOfModules.{w} (O.over U))))
      (changeComplex : CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero) ⋙
          restrictComplexes[J, U, AddCommGrpCat.{w}] ≅
        CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), DU.forgetZero))
      (truncationMod : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
          goodTruncationArrow (SheafOfModules.{w} O)) ⋙
            (SheafOfModules.overFunctor O U).mapArrow) ≅
        CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
            goodTruncationArrow (SheafOfModules.{w} (O.over U))))))
      (truncation : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
          goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (W).mapArrow) ⋙
            (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
        CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
            goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙
            (SheafOfModules.toSheaf (O.over U)).mapArrow))),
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
              ((truncationMod.hom.app K).right.val.app (op V) m)))) := by
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  haveI hLim : PreservesFiniteLimits (SheafOfModules.overFunctor O U) :=
    inferInstanceAs (PreservesFiniteLimits
      (SheafOfModules.pushforward (𝟙 (O.over U))))
  haveI hColim : PreservesFiniteColimits (SheafOfModules.overFunctor O U) := by
    haveI : HasSheafify (J.over U) AddCommGrpCat.{w} :=
      (abelianSheafification_of_slices (J.over U)).1
    haveI : (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w} :=
      (abelianSheafification_of_slices (J.over U)).2
    haveI : HasSheafify J AddCommGrpCat.{w} := (abelianSheafification_of_slices J).1
    haveI : J.WEqualsLocallyBijective AddCommGrpCat.{w} :=
      (abelianSheafification_of_slices J).2
    haveI := Stacks.SheafOfModules.pushforward_preservesColimits (Over.forget U)
      (𝟙 (O.over U))
    exact Limits.PreservesColimitsOfSize.preservesFiniteColimits
      (SheafOfModules.pushforward (𝟙 (O.over U)))
  haveI hRinst : (SheafOfModules.overFunctor O U).PreservesZeroMorphisms :=
    inferInstance
  haveI : (SheafOfModules.overFunctor O U).Additive :=
    Functor.additive_of_preserves_binary_products _
  haveI : (SheafOfModules.toSheaf O).PreservesZeroMorphisms := D.forgetZero
  haveI : (SheafOfModules.toSheaf (O.over U)).PreservesZeroMorphisms := DU.forgetZero
  haveI : HasSheafify J AddCommGrpCat.{w} := (abelianSheafification_of_slices J).1
  haveI : J.WEqualsLocallyBijective AddCommGrpCat.{w} :=
    (abelianSheafification_of_slices J).2
  letI : Preadditive (Sheaf J AddCommGrpCat.{w}) := hA.toPreadditive
  letI : Preadditive (Sheaf (J.over U) AddCommGrpCat.{w}) := hU.toPreadditive
  haveI : PreservesFiniteLimits (J.overPullback AddCommGrpCat.{w} U) := by
    change PreservesFiniteLimits ((Over.forget U).sheafPushforwardContinuous
      AddCommGrpCat.{w} (J.over U) J)
    infer_instance
  haveI : (J.overPullback AddCommGrpCat.{w} U).PreservesZeroMorphisms :=
    inferInstance
  haveI : ((SheafOfModules.overFunctor O U) ⋙
      SheafOfModules.toSheaf (O.over U)).PreservesZeroMorphisms := inferInstance
  haveI : ((SheafOfModules.toSheaf O) ⋙
      J.overPullback AddCommGrpCat.{w} U).PreservesZeroMorphisms := inferInstance
  let E : (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)) ≅
      (SheafOfModules.toSheaf O ⋙ J.overPullback AddCommGrpCat.{w} U) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by cat_disch)
  let changeComplex :=
    Functor.isoWhiskerLeft _
        (eqToIso (overPullbackCochainComplex_eq_mapHomologicalComplex J U
          AddCommGrpCat.{w} (inferInstance))) ≪≫
      Functor.mapHomologicalComplexCompIso E.symm (.up ℤ) ≪≫
      NatIso.mapHomologicalComplex E.symm (.up ℤ) ≪≫
      (Functor.mapHomologicalComplexCompIso E (.up ℤ)).symm
  obtain ⟨truncation, truncationMod, hsec⟩ :=
    moduleRestrictionTruncationComparison J O U hRinst
  exact ⟨⟨hRinst, (SheafOfModules.overFunctor O U).mapDerivedCategory,
    (SheafOfModules.overFunctor O U).mapDerivedCategoryFactors, changeComplex,
    truncationMod, truncation, hsec⟩⟩

end Slice

end ScalarData

end HodgeAtoms.Stack
