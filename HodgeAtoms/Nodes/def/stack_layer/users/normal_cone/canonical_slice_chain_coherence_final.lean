module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_chain_coherence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.canonical_derived_picard_slice_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_slice_chain_coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_slice_chain_coherence_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment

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

/-- In a derived Picard assignment the chain maps are the additive quotient pushforwards. -/
private theorem chain_heq_of_isDerivedPicardAssignment
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {X D : Type*} [Category* X] [Category* D]
    (trunc : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w})) (Q : X ⥤ D)
    {H : X → PicardStackDiagram Cᵒᵖ} {h : ∀ K, (H K).Transition}
    {map : PicardStackDiagram.LocalizedMaps H h Q.obj}
    {chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)}
    (hAssign : IsDerivedPicardAssignment J trunc Q H h (@map) (@chain))
    {K L : X} (g : K ⟶ L) :
    HEq (chain g) (additiveQuotientPushforward J (trunc.map g)) := by
  obtain ⟨m, hm, heq⟩ := hAssign.2.1 g
  exact heq.trans (heq_of_eq (additiveQuotientPushforward_unique J hm
    (additiveQuotientPushforward_spec J (trunc.map g))))

/-- Chain coherence for any family of slice data whose direct comparisons are the
arrow-level quotient restrictions along the good-truncation isomorphism. -/
private theorem hasChainCoherence_of_comparison
    {F : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
      (fun K => by
        change (PicardStackDiagram.ofArrow J _).Transition
        exact @quotientPicardRestriction _ _ J _ _ _)
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (slices : ∀ U : C, DerivedPicardSliceData J U (@F))
    (hcomp : ∀ (U : C) (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _),
      let T := transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
      let TU := transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive)
      let R := overPullbackCochainComplex J U AddCommGrpCat.{w}
      let S := J.overPullback AddCommGrpCat.{w} U
      let eTrunc : T ⋙ S.mapArrow ≅ R ⋙ TU :=
        overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U
      HEq ((slices U).comparison K)
        (quotientPicardSliceComparison J U (d := T.obj K)
          (Iso.app (F := T ⋙ S.mapArrow) (G := R ⋙ TU) eTrunc K))) :
    DerivedPicardSliceData.HasChainCoherence J (F := @F) slices := by
  intro U V f
  have hprimed := primedAtSlices (J := J) f
    (z'J := ObjectProperty.instHasZeroMorphismsFullSubcategory _)
    (z'U := ObjectProperty.instHasZeroMorphismsFullSubcategory _)
    (z'V := ObjectProperty.instHasZeroMorphismsFullSubcategory _)
    (hG := ⟨fun _ _ => rfl⟩) (hS := ⟨fun _ _ => rfl⟩) (hD := ⟨fun _ _ => rfl⟩)
  dsimp only at hprimed
  refine transportPrimed f (overPullbackCochainComplex J U AddCommGrpCat.{w})
    (overPullbackCochainComplex J V AddCommGrpCat.{w}) _ hprimed ?d ?dU ?dV ?fu ?fv ?hf ?hd
  case d =>
    intro K
    dsimp only [derivedPicardDiagram, Function.comp_apply, id_eq]
  case dU =>
    intro K
    dsimp only [derivedPicardDiagram, Function.comp_apply, id_eq]
  case dV =>
    intro K
    dsimp only [derivedPicardDiagram, Function.comp_apply, id_eq]
  case fu =>
    intro K L g
    dsimp only [id_eq]
    with_reducible_and_instances
      exact chain_heq_of_isDerivedPicardAssignment (J.over U) _ _ (slices U).assignment g
  case fv =>
    intro K L g
    dsimp only [id_eq]
    with_reducible_and_instances
      exact chain_heq_of_isDerivedPicardAssignment (J.over V) _ _ (slices V).assignment g
  case hf =>
    intro K
    with_reducible_and_instances exact hcomp U K
  case hd =>
    intro K
    with_reducible_and_instances exact hcomp V K

/-- The canonical family of derived Picard slice data has chain coherence. -/
theorem canonicalSliceChainCoherenceFinal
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
    (FU : ∀ W : C, PicardStackDiagram.LocalizedMaps (derivedPicardDiagram (J.over W))
      (fun _ => by
        change (PicardStackDiagram.ofArrow (J.over W) _).Transition
        exact @quotientPicardRestriction _ _ (J.over W) _ _ _)
      (DerivedCategory.Q (C := Sheaf (J.over W) AddCommGrpCat.{w})).obj)
    (chainU : ∀ (W : C) {K L}, (K ⟶ L) →
      ((derivedPicardDiagram (J.over W)) K).Hom ((derivedPicardDiagram (J.over W)) L)
        ((fun _ => by
          change (PicardStackDiagram.ofArrow (J.over W) _).Transition
          exact @quotientPicardRestriction _ _ (J.over W) _ _ _) K)
        ((fun _ => by
          change (PicardStackDiagram.ofArrow (J.over W) _).Transition
          exact @quotientPicardRestriction _ _ (J.over W) _ _ _) L))
    (hAssignU : ∀ W : C, IsDerivedPicardAssignment (J.over W)
      (transportedGoodTruncationArrow (A := Sheaf (J.over W) AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice W).toPreadditive))
      (DerivedCategory.Q (C := Sheaf (J.over W) AddCommGrpCat.{w}))
      (derivedPicardDiagram (J.over W))
      (fun _ => by
        change (PicardStackDiagram.ofArrow (J.over W) _).Transition
        exact @quotientPicardRestriction _ _ (J.over W) _ _ _)
      (FU W) (chainU W)) :
    DerivedPicardSliceData.HasChainCoherence J (F := @F)
      (fun W => canonicalDerivedPicardSliceData (J := J) W (F := F) chain hAssign (FU W)
        (chainU W) (hAssignU W)) :=
  hasChainCoherence_of_comparison J (F := @F) _ fun U K =>
    canonicalDerivedPicardSliceData_comparison (J := J) U (F := F) chain hAssign (FU U)
      (chainU U) (hAssignU U) K

set_option quotPrecheck false in
local notation "restrictComplexes[" J' "," X "," A "]" =>
  HodgeAtoms.Stack.overPullbackCochainComplex J' X A

/-- The canonical family of slice data has chain coherence along arrows,
provided its comparisons are additive equivalences satisfying the base chain
squares (the hComp of [node:derived_picard_slice_choose_chain]). -/
@[blueprint "canonical_slice_chain_coherence"]
theorem canonicalSliceChainCoherence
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
    (hComp : ∀ (U : C),
      (∀ K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _,
        PicardStackDiagram.IsEquivalence
          ((canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign (FU U)
            (chainU U) (hAssignU U)).comparison K)) ∧
      (∀ {K L : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
          (g : K ⟶ L),
        (((chain g).reindex (Over.forget U).op).comp
          ((canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign (FU U)
            (chainU U) (hAssignU U)).comparison L)).IsIsomorphic
          (((canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign (FU U)
            (chainU U) (hAssignU U)).comparison K).comp
            ((canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign (FU U)
              (chainU U) (hAssignU U)).chain
              ((restrictComplexes[J, U, AddCommGrpCat.{w}]).map g))))) :
    DerivedPicardSliceData.HasChainCoherence J (F := @F)
      (fun U => canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign (FU U)
        (chainU U) (hAssignU U)) :=
  canonicalSliceChainCoherenceFinal (J := J) F chain hAssign FU chainU hAssignU

end AbelianSheaves

end HodgeAtoms.Stack
