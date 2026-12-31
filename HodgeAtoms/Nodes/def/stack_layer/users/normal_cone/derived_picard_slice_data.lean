module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.over_pullback_cochain_complex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data_public.sliceRestrictionCompatibility

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

set_option maxHeartbeats 55000

/-- Regard a complex in the zero morphisms coming from an abelian structure as a complex in
the zero morphisms of the underlying category. The two zero structures coincide. -/
def transportComplexZero {A : Type*} [Category* A] (z z' : HasZeroMorphisms A) :
    @HomologicalComplex ℤ A _ z (.up ℤ) ⥤ @HomologicalComplex ℤ A _ z' (.up ℤ) := by
  obtain rfl : z = z' := Subsingleton.elim _ _
  exact 𝟭 _

/-- Transport cochain complexes to the chosen zero morphisms before taking good
truncation in degrees zero and one. -/
@[blueprint "HodgeAtoms.Stack.derivedPicardTrunc"]
noncomputable abbrev transportedGoodTruncationArrow {A : Type*} [Category* A]
    (z : HasZeroMorphisms A) [z' : HasZeroMorphisms A] [HasKernels A] [HasCokernels A] :
    @HomologicalComplex ℤ A _ z (.up ℤ) ⥤ Arrow A :=
  transportComplexZero z z' ⋙ goodTruncationArrow A


-- The transports match the zero morphisms used by derived localization.
set_option quotPrecheck false in
local notation "restrictComplexes[" J' "," X "," A "]" =>
  HodgeAtoms.Stack.overPullbackCochainComplex J' X A

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The quotient diagram of good truncation. -/
noncomputable abbrev derivedPicardDiagram :=
  PicardStackDiagram.ofArrow J ∘
    (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj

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

set_option maxHeartbeats 120000 in
/-- The derived maps on a slice, with their natural additive comparison to
the reindexed diagrams on the original site. -/
@[blueprint "derived_picard_slice_data"]
structure DerivedPicardSliceData (F : PicardStackDiagram.LocalizedMaps H₀ restrictionFamily[J, hA]
    (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj) where
  restrict : DerivedCategory (Sheaf J AddCommGrpCat.{w}) ⥤
    DerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})
  factors : (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) ⋙ restrict ≅
    restrictComplexes[J, U, AddCommGrpCat.{w}] ⋙
      (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w}))
  map : PicardStackDiagram.LocalizedMaps H₁ h₁
    (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj
  chain : ∀ {K L}, (K ⟶ L) → (H₁ K).Hom (H₁ L)
    (restrictionFamily[J.over U, hU] K) (restrictionFamily[J.over U, hU] L)
  comparison (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _) :
    ((H₀ K).reindex (Over.forget U).op).Hom
      (H₁ ((restrictComplexes[J, U, AddCommGrpCat.{w}]).obj K))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (h₀ K)) (h₁ _)
  assignment :
    let T : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)
    IsDerivedPicardAssignment (J.over U) T
      (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})) H₁ h₁ (@map) (@chain)
  naturality : PicardStackDiagram.IsNaturalRestriction (Over.forget U).op restrictComplexes[J, U, AddCommGrpCat.{w}] restrict
    (Q := (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})))
    (Q' := (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})))
    factors (H := H₀) (H' := H₁) (h := h₀) (h' := h₁) (@F) (@map) (by exact comparison)

end Slice

section Coherence

variable [hSlice : ∀ U : C, Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ (U : C) (V : Over U), HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ (U : C) (V : Over U), ((J.over U).over V).WEqualsLocallyBijective (Type w)]

/-- For each base arrow `f : V ⟶ U`, including identities, compatible slice data
admit a derived restriction functor with a localization factorization and additive
slice comparisons. `IsNaturalRestriction` requires additive equivalences and
localized-map naturality up to invertible monoidal modification. After the fibrewise
identity reindexing identification, the successive comparison consists of the
reindexed comparison to `U`, the slice equivalence, and the morphism assigned to
the chain map from successive to direct complex restriction.
`IsCompositeRestriction` compares this composite with the separate direct
comparison to `V` by an invertible monoidal modification. -/
@[no_expose]
def DerivedPicardSliceData.IsCompatible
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
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hV.toPreadditive))

end Coherence

end AbelianSheaves

end HodgeAtoms.Stack
