module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

-- The transports match the zero morphisms used by derived localization.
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

/-- Successive slice comparison at the level of complexes, before localization. -/
@[blueprint "derived_picard_slice_chain_coherence"]
def DerivedPicardSliceData.HasChainCoherence
    {F : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J) (restrictionFamily[J, hA])
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (slices : ∀ U : C, DerivedPicardSliceData J U (@F)) : Prop :=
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
        (restrictComplexes[J, U, AddCommGrpCat.{w}]) (restrictComplexes[J, V, AddCommGrpCat.{w}])
        (𝟭 _) (𝟭 _)
        (derivedPicardDiagram J) (derivedPicardDiagram (J.over U)) (derivedPicardDiagram (J.over V))
        (restrictionFamily[J, hA]) (restrictionFamily[J.over U, hSlice U])
        (restrictionFamily[J.over V, hSlice V]) ?_ ?_ ?_ ?_ ?_
      · intro K L g
        change K ⟶ L at g
        with_reducible exact @(slices U).chain K L g
      · intro K L g
        change K ⟶ L at g
        with_reducible exact @(slices V).chain K L g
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
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hV.toPreadditive))

end Coherence

end AbelianSheaves

end HodgeAtoms.Stack
