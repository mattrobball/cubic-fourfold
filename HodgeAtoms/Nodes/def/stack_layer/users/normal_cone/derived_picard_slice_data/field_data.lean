module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data

public section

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

section Slice

variable (U : C) [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]

local notation "H₀" => derivedPicardDiagram J
local notation "H₁" => derivedPicardDiagram (J.over U)
set_option quotPrecheck false in
local notation "h₀" => restrictionFamily[J, hA]
set_option quotPrecheck false in
local notation "h₁" => restrictionFamily[J.over U, hU]

/-- Naturality of the comparison for a prescribed restriction and assignment. -/
def DerivedPicardSliceData.IsNaturalComparison
    {F : PicardStackDiagram.LocalizedMaps H₀ restrictionFamily[J, hA]
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (restrict : DerivedCategory (Sheaf J AddCommGrpCat.{w}) ⥤
      DerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}))
    (factors : (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) ⋙ restrict ≅
      restrictComplexes[J, U, AddCommGrpCat.{w}] ⋙
        (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})))
    (maps : PicardStackDiagram.LocalizedMaps H₁ h₁
      (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj)
    (comparison : ∀ K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _,
      ((H₀ K).reindex (Over.forget U).op).Hom
        (H₁ ((restrictComplexes[J, U, AddCommGrpCat.{w}]).obj K))
        (PicardStackDiagram.reindexTransition (Over.forget U).op (h₀ K)) (h₁ _)) : Prop :=
    (PicardStackDiagram.IsNaturalRestriction (Over.forget U).op restrictComplexes[J, U, AddCommGrpCat.{w}]
      restrict (Q := (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})))
      (Q' := (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})))
      factors (H := H₀) (H' := H₁) (h := h₀) (h' := h₁) (@F) (@maps) (by exact comparison))

/-- The naturality predicate is the localized restriction square. -/
theorem DerivedPicardSliceData.isNaturalComparison_iff
    {F : PicardStackDiagram.LocalizedMaps H₀ restrictionFamily[J, hA]
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (restrict : DerivedCategory (Sheaf J AddCommGrpCat.{w}) ⥤
      DerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}))
    (factors : (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) ⋙ restrict ≅
      restrictComplexes[J, U, AddCommGrpCat.{w}] ⋙
        (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})))
    (maps : PicardStackDiagram.LocalizedMaps H₁ h₁
      (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj)
    (comparison : ∀ K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _,
      ((H₀ K).reindex (Over.forget U).op).Hom
        (H₁ ((restrictComplexes[J, U, AddCommGrpCat.{w}]).obj K))
        (PicardStackDiagram.reindexTransition (Over.forget U).op (h₀ K)) (h₁ _)) :
    DerivedPicardSliceData.IsNaturalComparison J U (F := @F)
      restrict factors (@maps) comparison ↔
    (PicardStackDiagram.IsNaturalRestriction (Over.forget U).op restrictComplexes[J, U, AddCommGrpCat.{w}]
      restrict (Q := (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})))
      (Q' := (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})))
      factors (H := H₀) (H' := H₁) (h := h₀) (h' := h₁) (@F) (@maps) (by exact comparison)) := by
  unfold DerivedPicardSliceData.IsNaturalComparison
  exact Iff.rfl

/-- Assemble the derived slice data from the restriction, assignment and comparison. -/
noncomputable def DerivedPicardSliceData.ofFields
    {F : PicardStackDiagram.LocalizedMaps H₀ restrictionFamily[J, hA]
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (restrict : DerivedCategory (Sheaf J AddCommGrpCat.{w}) ⥤
      DerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}))
    (factors : (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) ⋙ restrict ≅
      restrictComplexes[J, U, AddCommGrpCat.{w}] ⋙
        (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})))
    (maps : PicardStackDiagram.LocalizedMaps H₁ h₁
      (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj)
    (chain : ∀ {K L}, (K ⟶ L) → (H₁ K).Hom (H₁ L)
      (restrictionFamily[J.over U, hU] K) (restrictionFamily[J.over U, hU] L))
    (comparison : ∀ K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _,
      ((H₀ K).reindex (Over.forget U).op).Hom
        (H₁ ((restrictComplexes[J, U, AddCommGrpCat.{w}]).obj K))
        (PicardStackDiagram.reindexTransition (Over.forget U).op (h₀ K)) (h₁ _))
    (assignment :
      let T : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) ℤ _ _ ⥤
          Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
        transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
      IsDerivedPicardAssignment (J.over U) T
        (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})) H₁ h₁ (@maps) (@chain))
    (naturality : DerivedPicardSliceData.IsNaturalComparison J U (F := @F)
      restrict factors (@maps) comparison) :
    DerivedPicardSliceData J U (@F) :=
  ⟨restrict, factors, @maps, @chain, comparison, assignment, naturality⟩

/-- The assembled record has the supplied comparison at every complex. -/
theorem DerivedPicardSliceData.ofFields_comparison
    {F : PicardStackDiagram.LocalizedMaps H₀ restrictionFamily[J, hA]
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (restrict : DerivedCategory (Sheaf J AddCommGrpCat.{w}) ⥤
      DerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}))
    (factors : (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) ⋙ restrict ≅
      restrictComplexes[J, U, AddCommGrpCat.{w}] ⋙
        (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})))
    (maps : PicardStackDiagram.LocalizedMaps H₁ h₁
      (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj)
    (chain : ∀ {K L}, (K ⟶ L) → (H₁ K).Hom (H₁ L)
      (restrictionFamily[J.over U, hU] K) (restrictionFamily[J.over U, hU] L))
    (comparison : ∀ K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _,
      ((H₀ K).reindex (Over.forget U).op).Hom
        (H₁ ((restrictComplexes[J, U, AddCommGrpCat.{w}]).obj K))
        (PicardStackDiagram.reindexTransition (Over.forget U).op (h₀ K)) (h₁ _))
    (assignment :
      let T : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) ℤ _ _ ⥤
          Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
        transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
      IsDerivedPicardAssignment (J.over U) T
        (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})) H₁ h₁ (@maps) (@chain))
    (naturality : DerivedPicardSliceData.IsNaturalComparison J U (F := @F)
      restrict factors (@maps) comparison)
    (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _) :
    (DerivedPicardSliceData.ofFields J U (F := @F) restrict factors (@maps) (@chain)
      comparison assignment naturality).comparison K = comparison K := by
  unfold DerivedPicardSliceData.ofFields
  rfl

/-- Assemble the slice record from the bundled restriction and slice assignment. -/
noncomputable def DerivedPicardSliceData.ofChoicePackages
    {F : PicardStackDiagram.LocalizedMaps H₀ restrictionFamily[J, hA]
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (restriction : Σ RD : DerivedCategory (Sheaf J AddCommGrpCat.{w}) ⥤
        DerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}),
      DerivedCategory.Q ⋙ RD ≅ restrictComplexes[J, U, AddCommGrpCat.{w}] ⋙ DerivedCategory.Q)
    (slice : Σ maps : PicardStackDiagram.LocalizedMaps H₁ h₁
        (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj,
      { chain : ∀ {K L}, (K ⟶ L) → (H₁ K).Hom (H₁ L) (h₁ K) (h₁ L) //
        IsDerivedPicardAssignment (J.over U)
          (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive))
          DerivedCategory.Q H₁ h₁ (@maps) (@chain) })
    (comparison : ∀ K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _,
      ((H₀ K).reindex (Over.forget U).op).Hom
        (H₁ ((restrictComplexes[J, U, AddCommGrpCat.{w}]).obj K))
        (PicardStackDiagram.reindexTransition (Over.forget U).op (h₀ K)) (h₁ _))
    (naturality : DerivedPicardSliceData.IsNaturalComparison J U (F := @F)
      restriction.1 restriction.2 (@slice.1) comparison) :
    DerivedPicardSliceData J U (@F) :=
  DerivedPicardSliceData.ofFields J U (F := @F)
    restriction.1 restriction.2 (@slice.1) (@slice.2.val) comparison slice.2.property naturality

/-- The record assembled from the chosen packages has the supplied comparison. -/
theorem DerivedPicardSliceData.ofChoicePackages_comparison
    {F : PicardStackDiagram.LocalizedMaps H₀ restrictionFamily[J, hA]
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (restriction : Σ RD : DerivedCategory (Sheaf J AddCommGrpCat.{w}) ⥤
        DerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}),
      DerivedCategory.Q ⋙ RD ≅ restrictComplexes[J, U, AddCommGrpCat.{w}] ⋙ DerivedCategory.Q)
    (slice : Σ maps : PicardStackDiagram.LocalizedMaps H₁ h₁
        (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj,
      { chain : ∀ {K L}, (K ⟶ L) → (H₁ K).Hom (H₁ L) (h₁ K) (h₁ L) //
        IsDerivedPicardAssignment (J.over U)
          (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive))
          DerivedCategory.Q H₁ h₁ (@maps) (@chain) })
    (comparison : ∀ K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _,
      ((H₀ K).reindex (Over.forget U).op).Hom
        (H₁ ((restrictComplexes[J, U, AddCommGrpCat.{w}]).obj K))
        (PicardStackDiagram.reindexTransition (Over.forget U).op (h₀ K)) (h₁ _))
    (naturality : DerivedPicardSliceData.IsNaturalComparison J U (F := @F)
      restriction.1 restriction.2 (@slice.1) comparison)
    (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _) :
    (DerivedPicardSliceData.ofChoicePackages J U (F := @F) restriction slice
      comparison naturality).comparison K = comparison K := by
  unfold DerivedPicardSliceData.ofChoicePackages
  rw [DerivedPicardSliceData.ofFields_comparison]

/-- The record assembled from the chosen packages has the supplied chain representatives. -/
theorem DerivedPicardSliceData.ofChoicePackages_chain
    {F : PicardStackDiagram.LocalizedMaps H₀ restrictionFamily[J, hA]
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (restriction : Σ RD : DerivedCategory (Sheaf J AddCommGrpCat.{w}) ⥤
        DerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}),
      DerivedCategory.Q ⋙ RD ≅ restrictComplexes[J, U, AddCommGrpCat.{w}] ⋙ DerivedCategory.Q)
    (slice : Σ maps : PicardStackDiagram.LocalizedMaps H₁ h₁
        (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj,
      { chain : ∀ {K L}, (K ⟶ L) → (H₁ K).Hom (H₁ L) (h₁ K) (h₁ L) //
        IsDerivedPicardAssignment (J.over U)
          (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive))
          DerivedCategory.Q H₁ h₁ (@maps) (@chain) })
    (comparison : ∀ K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _,
      ((H₀ K).reindex (Over.forget U).op).Hom
        (H₁ ((restrictComplexes[J, U, AddCommGrpCat.{w}]).obj K))
        (PicardStackDiagram.reindexTransition (Over.forget U).op (h₀ K)) (h₁ _))
    (naturality : DerivedPicardSliceData.IsNaturalComparison J U (F := @F)
      restriction.1 restriction.2 (@slice.1) comparison) :
    ∀ {K L : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) ℤ _ _} (g : K ⟶ L),
      (DerivedPicardSliceData.ofChoicePackages J U (F := @F) restriction slice
        comparison naturality).chain g = slice.2.val g := by
  intro K L g
  unfold DerivedPicardSliceData.ofChoicePackages DerivedPicardSliceData.ofFields
  rfl

end Slice

end AbelianSheaves

end HodgeAtoms.Stack
