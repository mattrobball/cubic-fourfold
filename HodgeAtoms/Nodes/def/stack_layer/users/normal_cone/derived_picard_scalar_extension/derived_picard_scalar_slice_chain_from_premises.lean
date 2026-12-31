module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_chain_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_extension
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_restriction_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_truncation_linear
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_normalized_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction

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

/-- Coherent scalar extensions and a normalized linear truncation yield slice
chain compatibility. -/
@[blueprint "derived_picard_scalar_slice_chain_from_premises"]
theorem derivedPicard_scalarSliceChainFromPremises
    {F : PicardStackDiagram.LocalizedMaps H₀ h₀
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (D : DerivedPicardScalarData J O (@F))
    (b : DerivedPicardSliceData J U (@F))
    (DU : DerivedPicardScalarData (J.over U) (O.over U) (@b.map))
    (hcoh : CoherentScalarPicardExtension D.extension)
    (hcohU : CoherentScalarPicardExtension DU.extension)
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
              (SheafOfModules.toSheaf (O.over U)).mapArrow)))
    (hNorm : D.IsNormalizedSliceData J O U b DU hR changeComplex truncation) :
    D.IsChainCompatibleOnSlice J O U (F := @F) b DU := by
  obtain ⟨⟨truncationMod, hcompat⟩, hNorm⟩ := hNorm
  obtain ⟨⟨_, RD, e, _, _, _, _⟩⟩ := derivedPicard_scalarSliceRestrictionData J O U D b DU
  obtain ⟨η, hEquiv, hChain, hFibre, hSquare⟩ :=
    derivedPicard_scalarSliceEquivalence J O U D b DU hcoh hcohU hR
      changeComplex truncation
      (derivedPicard_scalarSliceTruncationLinear J O U D b DU hR truncation truncationMod
        hcompat)
      (fun K => by
        have h := hNorm K
        refine ⟨?ηcan, ?τcan, ?h1, ?h2, ?h3⟩
        case h3 => with_reducible exact h.choose_spec.2
        case h1 => with_reducible exact h.choose_spec.1
        case h2 => with_reducible exact additiveQuotientPushforward_spec (J.over U) _)
  exact ⟨hR, RD, e, changeComplex, truncation, η, hEquiv, hChain, hFibre, hSquare⟩

end Slice

end ScalarData

end HodgeAtoms.Stack
