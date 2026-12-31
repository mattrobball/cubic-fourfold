module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.canonical_derived_picard_slice_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension_slice_data

public section

universe w v u u_1

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory.{u_1, max u w, max (max (max (w + 1) u) w) v} (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

variable [hSlice : ∀ U : C, Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ (U : C) (V : Over U), HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ (U : C) (V : Over U), ((J.over U).over V).WEqualsLocallyBijective (Type w)]

/-- A derived Picard assignment together with slice assignments and compatible
slice data equal to the canonical family built from them. -/
@[blueprint "picard_stack_derived_extension_assignment_slice_data"]
theorem picardStack_derivedExtension_assignmentSliceData :
    ∃ (F : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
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
            exact @quotientPicardRestriction _ _ J _ _ _) L))
      (hAssign : IsDerivedPicardAssignment J
        (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive))
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w}))
        (derivedPicardDiagram J)
        (fun K => by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)
        (@F) (@chain))
      (FU : ∀ U : C, PicardStackDiagram.LocalizedMaps (derivedPicardDiagram (J.over U))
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
      (slices : ∀ U : C, DerivedPicardSliceData.{w, v, u, u_1, max (max u v) (w + 1)} J U (@F)),
      (∀ U : C, slices U =
        canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign (FU U)
          (chainU U) (hAssignU U)) ∧
        DerivedPicardSliceData.IsCompatible J (F := @F) slices := by
  obtain ⟨F, chain, hAssign⟩ := derivedPicard_assignment J
  obtain ⟨FU, chainU, hAssignU, slices, hCanon, hCompat⟩ :=
    picardStack_derivedExtension_sliceData (J := J) (@F) (@chain) hAssign
  exact ⟨F, chain, hAssign, FU, chainU, hAssignU, slices, hCanon, hCompat⟩

end AbelianSheaves

end HodgeAtoms.Stack
