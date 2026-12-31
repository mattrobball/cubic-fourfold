module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

/-- A functor preserving zero morphisms for one pair of zero-morphism
structures also preserves them for any other pair: the structure is a
subsingleton. -/
theorem preservesZeroMorphisms_changeZero {A B : Type*} [Category* A] [Category* B]
    {F : A ⥤ B} {zA : HasZeroMorphisms A} {zB : HasZeroMorphisms B}
    (zA' : HasZeroMorphisms A) (zB'' : HasZeroMorphisms B)
    (h : @Functor.PreservesZeroMorphisms _ _ _ _ zA zB F) :
    @Functor.PreservesZeroMorphisms _ _ _ _ zA' zB'' F := by
  obtain rfl : zA' = zA := Subsingleton.elim _ _
  obtain rfl : zB'' = zB := Subsingleton.elim _ _
  exact h

/-- Composing the degreewise map on cochain complexes with a transport of
zero-morphism structures is the degreewise map for the transported structure.
The two preservation proofs are unrelated: the class is a proposition. -/
theorem mapHomologicalComplex_comp_transportComplexZero
    {A B : Type*} [Category* A] [Category* B]
    {zA : HasZeroMorphisms A} {zB zB' : HasZeroMorphisms B} {F : A ⥤ B}
    (h : @Functor.PreservesZeroMorphisms _ _ _ _ zA zB F)
    (h' : @Functor.PreservesZeroMorphisms _ _ _ _ zA zB' F) :
    (@Functor.mapHomologicalComplex ℤ _ _ _ _ zA zB F h (.up ℤ)) ⋙
        transportComplexZero zB zB' =
      @Functor.mapHomologicalComplex ℤ _ _ _ _ zA zB' F h' (.up ℤ) := by
  obtain rfl : zB' = zB := Subsingleton.elim _ _
  have hself : transportComplexZero zB' zB' = 𝟭 _ := rfl
  rw [hself, Functor.comp_id]

set_option quotPrecheck false in
local notation "restrictComplexes[" J' "," X "," A "]" =>
  HodgeAtoms.Stack.overPullbackCochainComplex J' X A

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

set_option quotPrecheck false in
set_option hygiene false in
local notation "restrictionFamily[" site ", " abelian "]" =>
  (fun K : @CochainComplex (Sheaf site AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (abelian).toPreadditive) ℤ _ _ =>
    (show (derivedPicardDiagram site K).Transition from by
      change (PicardStackDiagram.ofArrow site _).Transition
      exact @quotientPicardRestriction _ _ site _ _ _))

section Coherence

variable [hSlice : ∀ U : C, Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ (U : C) (V : Over U), HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ (U : C) (V : Over U), ((J.over U).over V).WEqualsLocallyBijective (Type w)]

theorem DerivedPicardSliceData.isCompatible_def
    {F : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J) (restrictionFamily[J, hA])
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (slices : ∀ U : C, DerivedPicardSliceData J U (@F)) :
    DerivedPicardSliceData.IsCompatible J (F := @F) slices =
      ∀ {U V : C} (f : V ⟶ U),
        let compatible : (@CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _
            (@Preadditive.preadditiveHasZeroMorphisms _ _
                (inferInstance : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})).toPreadditive) ℤ _ _ ⥤
            @CochainComplex (Sheaf (J.over V) AddCommGrpCat.{w}) _
            (@Preadditive.preadditiveHasZeroMorphisms _ _
                (inferInstance : Abelian (Sheaf (J.over V) AddCommGrpCat.{w})).toPreadditive) ℤ _ _) → Prop := by
          refine sliceRestrictionCompatibility f
            (X := @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _)
            (XU := @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _
              (@Preadditive.preadditiveHasZeroMorphisms _ _
                (inferInstance : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})).toPreadditive) ℤ _ _)
            (XV := @CochainComplex (Sheaf (J.over V) AddCommGrpCat.{w}) _
              (@Preadditive.preadditiveHasZeroMorphisms _ _
                (inferInstance : Abelian (Sheaf (J.over V) AddCommGrpCat.{w})).toPreadditive) ℤ _ _)
            (DU := DerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}))
            (DV := DerivedCategory (Sheaf (J.over V) AddCommGrpCat.{w}))
            (restrictComplexes[J, U, AddCommGrpCat.{w}]) (restrictComplexes[J, V, AddCommGrpCat.{w}])
            (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w}))
            (DerivedCategory.Q (C := Sheaf (J.over V) AddCommGrpCat.{w}))
            (derivedPicardDiagram J) (derivedPicardDiagram (J.over U)) (derivedPicardDiagram (J.over V))
            (restrictionFamily[J, hA]) (restrictionFamily[J.over U, hSlice U])
            (restrictionFamily[J.over V, hSlice V]) ?_ ?_ ?_ ?_ ?_
          · with_reducible exact @(slices U).map
          · with_reducible exact @(slices V).map
          · intro K
            with_reducible exact (slices U).comparison K
          · intro K
            with_reducible exact (slices V).comparison K
          · intro K L g
            change K ⟶ L at g
            with_reducible exact @(slices V).chain K L g
        compatible (by
          letI hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w}) := inferInstance
          letI hV : Abelian (Sheaf (J.over V) AddCommGrpCat.{w}) := inferInstance
          let S := J.overMapPullback AddCommGrpCat.{w} f
          letI : S.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
          exact transportComplexZero
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
              inferInstance ⋙ S.mapHomologicalComplex (.up ℤ) ⋙
            transportComplexZero inferInstance
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hV.toPreadditive)) := by
  rfl

end Coherence

end AbelianSheaves

end HodgeAtoms.Stack
