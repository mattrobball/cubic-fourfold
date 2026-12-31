module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_slice_chain_coherence_final
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_slice_base_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_localize_chain
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.canonical_derived_picard_slice_data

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

/-- Slice data equal at every `U` to the canonical derived Picard slice datum
(`canonicalDerivedPicardSliceData`, built from a derived Picard assignment on `C`
and on every `C/U`) satisfy `DerivedPicardSliceData.IsCompatible`: for every base
arrow `f : V ⟶ U`, including identities, there are a derived restriction functor
factoring localization through restriction of complexes, natural isomorphisms for
successive and direct restriction, and additive equivalences `η_f` with
localized-map naturality up to invertible monoidal modification, and the successive
comparison agrees with the direct comparison up to invertible monoidal
modification. Chain coherence comes from the canonical chain coherence and base
naturality, and compatibility follows from chain coherence. -/
@[blueprint "picard_stack_derived_extension_compatible_of_canonical"]
theorem picardStack_derivedExtension_compatibleOfCanonical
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
    (slices : ∀ U : C, DerivedPicardSliceData J U (@F))
    (hCanon : ∀ U : C, slices U =
      canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign (FU U)
        (chainU U) (hAssignU U)) :
    DerivedPicardSliceData.IsCompatible J (F := @F) slices := by
  have hCoherent : DerivedPicardSliceData.HasChainCoherence J (F := @F) slices := by
    have hSlices := funext hCanon
    rw [hSlices]
    apply canonicalSliceChainCoherence
    intro U
    exact canonicalSliceBaseNaturality J F chain hAssign U (FU U) (chainU U) (hAssignU U)
  with_reducible exact @DerivedPicardSliceData.isCompatible_of_hasChainCoherence C _ J _ _ _ _ hSlice _ _ _ (@F) slices hCoherent

end AbelianSheaves

end HodgeAtoms.Stack
