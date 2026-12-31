module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.canonical_derived_picard_slice_data

@[expose] public section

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

/-- Choose derived Picard assignments on the slices and derived Picard slice
data over every base object by the canonical construction of
`canonical_derived_picard_slice_data` from those assignments, recording that
the chosen family is the canonical one for them. -/
@[blueprint "derived_picard_slice_choose_data"]
theorem derivedPicard_sliceChooseData :
    ∀ (F : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
      (fun K => by
        change (PicardStackDiagram.ofArrow J _).Transition
        exact @quotientPicardRestriction _ _ J _ _ _)
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj)
      (chain : ∀ {K L}, (K ⟶ L) →
        ((derivedPicardDiagram J) K).Hom ((derivedPicardDiagram J) L)
          ((fun K => by
            change (PicardStackDiagram.ofArrow J _).Transition
            exact @quotientPicardRestriction _ _ J _ _ _) K)
          ((fun K => by
            change (PicardStackDiagram.ofArrow J _).Transition
            exact @quotientPicardRestriction _ _ J _ _ _) L)),
      (hAssign : IsDerivedPicardAssignment J
        (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive))
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w}))
        (derivedPicardDiagram J)
        (fun K => by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)
        (@F) (@chain)) →
      ∃ (FU : ∀ U : C, PicardStackDiagram.LocalizedMaps (derivedPicardDiagram (J.over U))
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
          (FU U) (chainU U))
        (slices : ∀ U : C, DerivedPicardSliceData J U (@F)),
        ∀ U, slices U = canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign
          (FU U) (chainU U) (hAssignU U) := by
  intro F chain hAssign
  have hex : ∀ U : C, ∃ (FU : PicardStackDiagram.LocalizedMaps
        (derivedPicardDiagram (J.over U))
        (fun _ => by
          change (PicardStackDiagram.ofArrow (J.over U) _).Transition
          exact @quotientPicardRestriction _ _ (J.over U) _ _ _)
        (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj)
      (chainU : ∀ {K L}, (K ⟶ L) →
        ((derivedPicardDiagram (J.over U)) K).Hom ((derivedPicardDiagram (J.over U)) L)
          ((fun _ => by
            change (PicardStackDiagram.ofArrow (J.over U) _).Transition
            exact @quotientPicardRestriction _ _ (J.over U) _ _ _) K)
          ((fun _ => by
            change (PicardStackDiagram.ofArrow (J.over U) _).Transition
            exact @quotientPicardRestriction _ _ (J.over U) _ _ _) L)),
      IsDerivedPicardAssignment (J.over U)
        (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
          (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive))
        (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w}))
        (derivedPicardDiagram (J.over U))
        (fun _ => by
          change (PicardStackDiagram.ofArrow (J.over U) _).Transition
          exact @quotientPicardRestriction _ _ (J.over U) _ _ _)
        (@FU) (@chainU) := by
    intro U
    obtain ⟨FU, chainU, hAssignU⟩ := derivedPicard_assignment (hA := hSlice U) (J.over U)
    exact ⟨FU, chainU, hAssignU⟩
  choose FU chainU hAssignU using hex
  exact ⟨FU, chainU, hAssignU,
    fun U => canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign (FU U)
      (chainU U) (hAssignU U), fun U => rfl⟩

end AbelianSheaves

end HodgeAtoms.Stack
