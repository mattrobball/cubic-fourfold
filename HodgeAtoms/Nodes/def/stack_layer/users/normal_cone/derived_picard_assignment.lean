module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.truncated_picard_pushforward_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.localized_quotient_picard_assignment

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

omit [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})] in
/-- The derived Picard diagram and its transitions are those of the good-truncation arrow. -/
theorem derivedPicardDiagram_agreement :
    let H := derivedPicardDiagram J
    let T := transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
    let h : ∀ K, (H K).Transition := fun K => by
      change (PicardStackDiagram.ofArrow J _).Transition
      exact @quotientPicardRestriction _ _ J _ _ _
    ∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J (T.obj K), quotientPicardRestriction J (T.obj K)⟩ := by
  intro H T h K
  rfl

/-- Part (a) of the derived Picard extension: the quotient of good truncation
extends to a derived Picard assignment, with chain representatives given by
additive quotient pushforwards. -/
@[blueprint "derived_picard_assignment"]
theorem derivedPicard_assignment :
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
    ∃ (F : PicardStackDiagram.LocalizedMaps H h Q.obj)
      (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)),
      IsDerivedPicardAssignment J T Q H h (@F) (@chain) := by
  intro Q H T h
  let A := Sheaf J AddCommGrpCat.{w}
  let X := @CochainComplex A _
    (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _
  let W : MorphismProperty X := by
    letI : HasZeroMorphisms A :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    exact HomologicalComplex.quasiIso A (.up ℤ)
  have : Q.IsLocalization W := by
    dsimp only [Q, W]
    infer_instance
  have object_agreement (K : X) :
      (⟨H K, h K⟩ : Σ P, P.Transition) =
        ⟨PicardStackDiagram.ofArrow J (T.obj K), quotientPicardRestriction J (T.obj K)⟩ :=
    derivedPicardDiagram_agreement J K
  have denominators {K L : X} :=
    truncatedPicardPushforward_isEquivalence J T W rfl rfl (K := K) (L := L)
  clear_value h H T Q W
  exact exists_localizedQuotientPicardAssignment J T Q W
    (@denominators) H h object_agreement

/-- The package consisting of given derived Picard maps, their chain
representatives, and the proof that they satisfy the derived Picard assignment
predicate for good truncation. The maps and representatives are explicit
arguments: no witness is picked from the existence theorem. -/
@[no_expose] def chosenDerivedPicardAssignment
    (F : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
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
      (@F) (@chain)) :
    Σ F : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
        (fun K => by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj,
      { chain : ∀ {K L}, (K ⟶ L) →
          ((derivedPicardDiagram J) K).Hom ((derivedPicardDiagram J) L)
            ((fun K => by
              change (PicardStackDiagram.ofArrow J _).Transition
              exact @quotientPicardRestriction _ _ J _ _ _) K)
            ((fun K => by
              change (PicardStackDiagram.ofArrow J _).Transition
              exact @quotientPicardRestriction _ _ J _ _ _) L) //
        IsDerivedPicardAssignment J
          (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive))
          (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w}))
          (derivedPicardDiagram J)
          (fun K => by
            change (PicardStackDiagram.ofArrow J _).Transition
            exact @quotientPicardRestriction _ _ J _ _ _)
          (@F) (@chain) } :=
  ⟨F, ⟨chain, hAssign⟩⟩

end AbelianSheaves

end HodgeAtoms.Stack
