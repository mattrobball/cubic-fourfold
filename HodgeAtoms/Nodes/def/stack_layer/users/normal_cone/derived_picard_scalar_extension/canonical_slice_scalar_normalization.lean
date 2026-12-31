module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_normalized_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.module_restriction_truncation_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.canonical_slice_scalar_normalization_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.over_pullback_cochain_complex.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.canonical_derived_picard_slice_data

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.canonical_slice_scalar_normalization_core
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.canonical_slice_comparison_pushforward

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


private theorem overFunctor_preservesZeroMorphisms (O : Sheaf J RingCat.{w})
    (hM : Abelian (SheafOfModules.{w} O)) (U : C)
    (hMU : Abelian (SheafOfModules.{w} (O.over U))) :
    @Functor.PreservesZeroMorphisms _ _ _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
      (SheafOfModules.overFunctor O U) := by
  have h0 : (SheafOfModules.overFunctor O U).PreservesZeroMorphisms := inferInstance
  have hz1 : (inferInstance : HasZeroMorphisms (SheafOfModules.{w} O)) =
      @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive := Subsingleton.elim _ _
  have hz2 : (inferInstance : HasZeroMorphisms (SheafOfModules.{w} (O.over U))) =
      @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive := Subsingleton.elim _ _
  exact cast (congrArg₂ (fun z1 z2 => @Functor.PreservesZeroMorphisms _ _ _ _ z1 z2
    (SheafOfModules.overFunctor O U)) hz1 hz2) h0

section

-- Compare diagrams and truncations by their arguments, never by their existence proofs.
set_option allowUnsafeReducibility true in
attribute [local irreducible] quotientPicardMonoidal quotientPicardSymmetric
  transportedGoodTruncationArrow

/-- Normalization over a slice datum whose comparisons are the canonical restriction followed by the
pushforward along the good truncation isomorphism: the truncation comparison is built from the
canonical restriction data corrected by the comparisons in `D` and `DU`. -/
theorem canonicalSliceScalarNormalization_of_comparison :
    let Q := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})
    let H := derivedPicardDiagram J
    let T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf J AddCommGrpCat.{w}) :=
      transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
    let h : ∀ K, (H K).Transition := fun K => by
      change (PicardStackDiagram.ofArrow J _).Transition
      exact @quotientPicardRestriction _ _ J _ _ _
    ∀ (F : PicardStackDiagram.LocalizedMaps H h Q.obj),
      ∀ O : Sheaf J RingCat.{w},
        ∀ (hM : Abelian (SheafOfModules.{w} O)),
          letI := hM
          letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
          ∀ (D : DerivedPicardScalarData J O (@F)) (U : C)
            (hMU : Abelian (SheafOfModules.{w} (O.over U))),
            letI := hMU
            letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
            ∀ (b : DerivedPicardSliceData J U (@F))
    (_ : letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
        @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
      letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
        @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
      ∀ (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _)
      (η : ((PicardStackDiagram.ofArrow J ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj K)).reindex (Over.forget U).op).Hom
        (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj K)))
        (PicardStackDiagram.reindexTransition (Over.forget U).op
          (quotientPicardRestriction J ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj K)))
        (quotientPicardRestriction (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj K)))),
      η = quotientPicardSliceRestriction J U ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj K) →
      ∀ (c : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj K) ⟶
        (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive)).obj
          ((overPullbackCochainComplex J U AddCommGrpCat.{w}).obj K)),
      c = (@overPullbackGoodTruncationIso _ _ J U hA (hSlice U) _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) _ _).hom.app K →
      HEq (b.comparison K) (η.comp (additiveQuotientPushforward (J.over U)
        (d := (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj K))
        (e := (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive)).obj
          ((overPullbackCochainComplex J U AddCommGrpCat.{w}).obj K)) c)))
              (DU : DerivedPicardScalarData (J.over U) (O.over U) (@b.map)),
              ∃ hR changeComplex truncation,
                D.IsNormalizedSliceData J O U b DU hR changeComplex truncation := by
  intro Q H T h F O hM D U hMU b hb DU
  letI : Abelian (SheafOfModules.{w} O) := hM
  letI : HasDerivedCategory (SheafOfModules.{w} O) := HasDerivedCategory.standard _
  letI : Abelian (SheafOfModules.{w} (O.over U)) := hMU
  letI : HasDerivedCategory (SheafOfModules.{w} (O.over U)) := HasDerivedCategory.standard _
  have hR := overFunctor_preservesZeroMorphisms J O hM U hMU
  obtain ⟨trunc0, changeComplex, truncMod0, hagree, hAeq⟩ := canonicalSliceScalarNormalizationAuxCore J F O hM D U hMU (@b.map) DU hR
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  letI := D.forgetZero
  letI := hR
  letI := DU.forgetZero
  refine ⟨hR, changeComplex, trunc0, ⟨truncMod0, hagree⟩, fun K =>
    ⟨quotientPicardSliceRestriction J U _, quotientPicardSliceTensorLaw_restriction J U _, ?_⟩⟩
  exact hb _ _ rfl _ ((canonicalSliceScalarNormalizationAssoc4 _ _ _ _).symm.trans (hAeq K))

end

/-- Normalization exists for every scalar comparison datum over the canonical
slice family: the truncation comparison is built from the canonical
restriction data corrected by the comparisons in `D` and `DU`, so that the
composite arrow comparison is the one defining the canonical slice
comparison. -/
@[blueprint "canonical_slice_scalar_normalization"]
theorem canonicalSliceScalarNormalization :
    let Q := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})
    let H := derivedPicardDiagram J
    let T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf J AddCommGrpCat.{w}) :=
      transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
    let h : ∀ K, (H K).Transition := fun K => by
      change (PicardStackDiagram.ofArrow J _).Transition
      exact @quotientPicardRestriction _ _ J _ _ _
    ∀ (F : PicardStackDiagram.LocalizedMaps H h Q.obj)
      (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
      (hAssign : IsDerivedPicardAssignment J T Q H h (@F) (@chain)),
      ∀ (FU : ∀ U : C, PicardStackDiagram.LocalizedMaps (derivedPicardDiagram (J.over U))
          (fun _ => by
            change (PicardStackDiagram.ofArrow (J.over U) _).Transition
            exact @quotientPicardRestriction _ _ (J.over U) _ _ _)
          (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj)
        (chainU : ∀ (U : C) {K L}, (K ⟶ L) →
          ((derivedPicardDiagram (J.over U)) K).Hom ((derivedPicardDiagram (J.over U)) L)
            ((fun _ => by
              change (PicardStackDiagram.ofArrow (J.over U) _).Transition
              exact @quotientPicardRestriction _ _ (J.over U) _ _ _) K)
            ((fun _ => by
              change (PicardStackDiagram.ofArrow (J.over U) _).Transition
              exact @quotientPicardRestriction _ _ (J.over U) _ _ _) L))
        (hAssignU : ∀ U : C, IsDerivedPicardAssignment (J.over U)
          (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive))
          (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w}))
          (derivedPicardDiagram (J.over U))
          (fun _ => by
            change (PicardStackDiagram.ofArrow (J.over U) _).Transition
            exact @quotientPicardRestriction _ _ (J.over U) _ _ _)
          (FU U) (chainU U)),
      ∀ O : Sheaf J RingCat.{w},
        ∀ (hM : Abelian (SheafOfModules.{w} O)),
          letI := hM
          letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
          ∀ (D : DerivedPicardScalarData J O (@F)) (U : C)
            (hMU : Abelian (SheafOfModules.{w} (O.over U))),
            letI := hMU
            letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
            ∀ (DU : DerivedPicardScalarData (J.over U) (O.over U)
                (@(canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign
                  (FU U) (chainU U) (hAssignU U)).map)),
              ∃ hR changeComplex truncation,
                D.IsNormalizedSliceData J O U
                  (canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign
                    (FU U) (chainU U) (hAssignU U)) DU hR changeComplex truncation := by
  intro Q H T h F chain hAssign FU chainU hAssignU O hM D U hMU DU
  exact canonicalSliceScalarNormalization_of_comparison J (@F) O hM D U hMU (canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign
      (FU U) (chainU U) (hAssignU U))
    (fun K η hη c hc => by
      subst hη
      exact canonicalDerivedPicardSliceData_comparison_pushforward J U chain hAssign (FU U)
        (chainU U) (hAssignU U) K c hc) DU

end AbelianSheaves

end HodgeAtoms.Stack
