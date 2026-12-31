module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data.field_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_localize_chain.picard_localized_chain_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.over_pullback_derived_factorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.over_pullback_good_truncation_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.slice_chain_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

open PicardStackDiagram in
/-- The canonical chain comparison is natural on localized maps that admit right roofs. -/
private theorem PicardStackDiagram.isNaturalRestriction_of_chainSquares
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {X : Type ux} [Category.{vx} X] {XU : Type uxu} [Category.{vxu} XU]
    (R : X ⥤ XU)
    (T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w}))
    (TU : XU ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    (eTrunc : T ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅ R ⋙ TU)
    (H : X → PicardStackDiagram.{u, v, max u v (w + 1), max u v w} Cᵒᵖ)
    (h : ∀ K, (H K).Transition)
    (chain : ∀ {K L : X}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (hDiag : ∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J (T.obj K), quotientPicardRestriction J (T.obj K)⟩)
    (hChain : ∀ {K L : X} (g : K ⟶ L),
      ∃ g' : (PicardStackDiagram.ofArrow J (T.obj K)).Hom
          (PicardStackDiagram.ofArrow J (T.obj L))
          (quotientPicardRestriction J (T.obj K)) (quotientPicardRestriction J (T.obj L)),
        IsAdditiveQuotientPushforward J (T.map g) g' ∧ HEq (chain g) g')
    (HU : XU → PicardStackDiagram.{max u v, v, max u v (w + 1), max u v w} (Over U)ᵒᵖ)
    (hU : ∀ K, (HU K).Transition)
    (chainU : ∀ {K L : XU}, (K ⟶ L) → (HU K).Hom (HU L) (hU K) (hU L))
    (hDiagU : ∀ K, (⟨HU K, hU K⟩ : Σ P, P.Transition) =
      ⟨PicardStackDiagram.ofArrow (J.over U) (TU.obj K),
        quotientPicardRestriction (J.over U) (TU.obj K)⟩)
    (hChainU : ∀ {K L : XU} (g : K ⟶ L),
      ∃ g' : (PicardStackDiagram.ofArrow (J.over U) (TU.obj K)).Hom
          (PicardStackDiagram.ofArrow (J.over U) (TU.obj L))
          (quotientPicardRestriction (J.over U) (TU.obj K))
          (quotientPicardRestriction (J.over U) (TU.obj L)),
        IsAdditiveQuotientPushforward (J.over U) (TU.map g) g' ∧ HEq (chainU g) g')
    {D D' : Type*} [Category* D] [Category* D']
    (Q : X ⥤ D) (Q' : XU ⥤ D')
    (RD : D ⥤ D') (fac : Q ⋙ RD ≅ R ⋙ Q')
    (F : LocalizedMaps H h Q.obj) (FU : LocalizedMaps HU hU Q'.obj)
    (hF : IsLocalizedAssignment H h Q (@F) (@chain))
    (hFU : IsLocalizedAssignment HU hU Q' (@FU) (@chainU))
    (hRoof : ∀ {K L} (f : Q.obj K ⟶ Q.obj L),
      ∃ (P : X) (s : P ⟶ K) (g : P ⟶ L), IsIso (Q.map s) ∧ Q.map s ≫ f = Q.map g) :
    IsNaturalRestriction (Over.forget U).op R RD fac (@F) (@FU)
      (sliceChainComparisonMap J U R T TU eTrunc H h hDiag HU hU hDiagU) := by
  let comp := sliceChainComparisonMap J U R T TU eTrunc H h hDiag HU hU hDiagU
  have hComp := sliceChainComparisonMap_spec J U R T TU eTrunc H h
    @chain hDiag @hChain HU hU @chainU hDiagU @hChainU
  refine isNaturalRestriction_of_roofs (Over.forget U).op R RD fac
    @F @FU @chain @chainU hF hFU comp hComp.1 ?_ @hRoof
  intro K L g
  let c : LocalizedMaps H h id := fun {_ _} f => @chain _ _ f
  let cU : LocalizedMaps HU hU id := fun {_ _} f => @chainU _ _ f
  exact localizedChainSquare (Over.forget U).op R Q Q' @F @FU @c @cU comp g
    (hF.1 g) (hFU.1 (R.map g)) (hComp.2 g)

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

variable [hSlice : ∀ U : C, Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ (U : C) (V : Over U), HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ (U : C) (V : Over U), ((J.over U).over V).WEqualsLocallyBijective (Type w)]

section Assembly

variable (U : C)
  {F : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
    (fun _ => by
      change (PicardStackDiagram.ofArrow J _).Transition
      exact @quotientPicardRestriction _ _ J _ _ _)
    (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
  (chain : ∀ {K L}, (K ⟶ L) →
    ((derivedPicardDiagram J) K).Hom ((derivedPicardDiagram J) L)
      ((fun _ => by
        change (PicardStackDiagram.ofArrow J _).Transition
        exact @quotientPicardRestriction _ _ J _ _ _) K)
      ((fun _ => by
        change (PicardStackDiagram.ofArrow J _).Transition
        exact @quotientPicardRestriction _ _ J _ _ _) L))
  (hAssign : IsDerivedPicardAssignment J
    (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive))
    (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w}))
    (derivedPicardDiagram J)
    (fun _ => by
      change (PicardStackDiagram.ofArrow J _).Transition
      exact @quotientPicardRestriction _ _ J _ _ _)
    (@F) (@chain))
  (FU : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram (J.over U))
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
        exact @quotientPicardRestriction _ _ (J.over U) _ _ _) L))
  (hAssignU : IsDerivedPicardAssignment (J.over U)
    (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive))
    (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w}))
    (derivedPicardDiagram (J.over U))
    (fun _ => by
      change (PicardStackDiagram.ofArrow (J.over U) _).Transition
      exact @quotientPicardRestriction _ _ (J.over U) _ _ _)
    (@FU) (@chainU))

/-- The arrow-level composite, transported to the diagrams of the chosen assignments. -/
private noncomputable def canonicalSliceComparisonMap :
    let R := overPullbackCochainComplex J U AddCommGrpCat.{w}
    let H := derivedPicardDiagram J
    let h : ∀ K, (H K).Transition := fun _ => by
      change (PicardStackDiagram.ofArrow J _).Transition
      exact @quotientPicardRestriction _ _ J _ _ _
    let HU := derivedPicardDiagram (J.over U)
    let hU : ∀ K, (HU K).Transition := fun _ => by
      change (PicardStackDiagram.ofArrow (J.over U) _).Transition
      exact @quotientPicardRestriction _ _ (J.over U) _ _ _
    ∀ K, ((H K).reindex (Over.forget U).op).Hom (HU (R.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (h K)) (hU (R.obj K)) := by
  intro R H h HU hU
  let T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf J AddCommGrpCat.{w}) :=
      transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
  let TU := transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
    (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive)
  let S := J.overPullback AddCommGrpCat.{w} U
  let eTrunc : T ⋙ S.mapArrow ≅ R ⋙ TU :=
    overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U
  exact sliceChainComparisonMap J U R T TU eTrunc H h
    (derivedPicardDiagram_agreement (hA := hA) J) HU hU
    (derivedPicardDiagram_agreement (hA := hSlice U) (J.over U))

private theorem derivedCategory_rightRoof
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {K L : CochainComplex A ℤ} (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ (P : CochainComplex A ℤ) (s : P ⟶ K) (g : P ⟶ L),
      IsIso (DerivedCategory.Q.map s) ∧ DerivedCategory.Q.map s ≫ f = DerivedCategory.Q.map g := by
  obtain ⟨P, s, hs, g, rfl⟩ := DerivedCategory.right_fac f
  exact ⟨P, s, g, hs, by simp⟩

include hAssign in
/-- The prescribed comparison intertwines the localized assignments. -/
private theorem canonicalSliceComparison_natural :
    let restriction := overPullbackDerivedFactorization (hA := hA) (hU := hSlice U) J U
    let slice := chosenDerivedPicardAssignment (hA := hSlice U) (J.over U) FU chainU hAssignU
    let comp := canonicalSliceComparisonMap J U
    DerivedPicardSliceData.IsNaturalComparison J U (F := @F)
      restriction.1 restriction.2 (@slice.1) (fun K => by with_reducible exact comp K) := by
  intro restriction slice comp
  let R := overPullbackCochainComplex J U AddCommGrpCat.{w}
  let Q := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})
  let QU := DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})
  let H := derivedPicardDiagram J
  let HU := derivedPicardDiagram (J.over U)
  let h : ∀ K, (H K).Transition := fun _ => by
    change (PicardStackDiagram.ofArrow J _).Transition
    exact @quotientPicardRestriction _ _ J _ _ _
  let hU : ∀ K, (HU K).Transition := fun _ => by
    change (PicardStackDiagram.ofArrow (J.over U) _).Transition
    exact @quotientPicardRestriction _ _ (J.over U) _ _ _
  let T := transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
    (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
  let TU := transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
    (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive)
  let eTrunc := overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U
  have hChain := @hAssign.2.1
  have hChainU := @slice.2.property.2.1
  have hLoc := hAssign.2.2
  have hLocU := slice.2.property.2.2
  rw [DerivedPicardSliceData.isNaturalComparison_iff]
  dsimp only [comp, canonicalSliceComparisonMap]
  with_reducible
    refine PicardStackDiagram.isNaturalRestriction_of_chainSquares
      J U R T TU eTrunc H h (@chain) ?_ ?_ HU hU (@slice.2.val) ?_ ?_
      Q QU restriction.1 restriction.2 (@F) (@slice.1) hLoc hLocU ?_
  · intro K L g
    obtain ⟨m, hm, heq⟩ := hChain g
    exact ⟨m, hm, heq⟩
  · intro K L g
    obtain ⟨m, hm, heq⟩ := hChainU g
    exact ⟨m, hm, heq⟩
  · intro K L g
    exact derivedCategory_rightRoof g

/-- Derived Picard slice data with comparison given by arrow-level quotient
restriction followed by the good-truncation isomorphism. -/
@[blueprint "canonical_derived_picard_slice_data"]
noncomputable def canonicalDerivedPicardSliceData :
    DerivedPicardSliceData J U (@F) := by
  refine DerivedPicardSliceData.ofChoicePackages J U (hA := hA) (hU := hSlice U)
    (F := @F) ?_ ?_ ?_ ?_
  · with_reducible
      exact overPullbackDerivedFactorization (hA := hA) (hU := hSlice U) J U
  · with_reducible
      exact chosenDerivedPicardAssignment (hA := hSlice U) (J.over U) FU chainU hAssignU
  · intro K
    with_reducible exact canonicalSliceComparisonMap J U K
  · with_reducible
      exact canonicalSliceComparison_natural J U (F := @F) (@chain) hAssign FU chainU hAssignU

/-- The comparison field is the arrow-level quotient restriction followed by
pushforward along the component of the good-truncation isomorphism. -/
theorem canonicalDerivedPicardSliceData_comparison
    (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _) :
    let T := transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
    let TU := transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive)
    let R := overPullbackCochainComplex J U AddCommGrpCat.{w}
    let S := J.overPullback AddCommGrpCat.{w} U
    let eTrunc : T ⋙ S.mapArrow ≅ R ⋙ TU :=
      overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U
    HEq ((canonicalDerivedPicardSliceData J U (F := @F) (@chain) hAssign FU chainU
      hAssignU).comparison K)
      (quotientPicardSliceComparison J U (d := T.obj K)
        (Iso.app (F := T ⋙ S.mapArrow) (G := R ⋙ TU) eTrunc K)) := by
  dsimp only [canonicalDerivedPicardSliceData]
  rw [DerivedPicardSliceData.ofChoicePackages_comparison]
  unfold canonicalSliceComparisonMap
  let T := transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
    (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
  let TU := transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
    (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive)
  let R := overPullbackCochainComplex J U AddCommGrpCat.{w}
  let eTrunc := overPullbackGoodTruncationIso (hA := hA) (hU := hSlice U) J U
  let H := derivedPicardDiagram J
  let h : ∀ L, (H L).Transition := fun _ => by
    change (PicardStackDiagram.ofArrow J _).Transition
    exact @quotientPicardRestriction _ _ J _ _ _
  let HU := derivedPicardDiagram (J.over U)
  let hU : ∀ L, (HU L).Transition := fun _ => by
    change (PicardStackDiagram.ofArrow (J.over U) _).Transition
    exact @quotientPicardRestriction _ _ (J.over U) _ _ _
  have formula := sliceChainComparisonMap_heq J U R T TU eTrunc H h
    (derivedPicardDiagram_agreement (hA := hA) J) HU hU
    (derivedPicardDiagram_agreement (hA := hSlice U) (J.over U)) K
  with_reducible exact formula


end Assembly

end AbelianSheaves

end HodgeAtoms.Stack
