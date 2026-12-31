module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.canonical_derived_picard_slice_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsNaturalRestriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws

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

set_option quotPrecheck false in
local notation "restrictComplexes[" J' "," X "," A "]" =>
  HodgeAtoms.Stack.overPullbackCochainComplex J' X A

/-- Base naturality of the canonical slice data: at each `U`, the canonical
comparison is an additive equivalence, and it intertwines the base chain maps
with the slice chain maps of the restricted complexes. -/
@[blueprint "canonical_slice_base_naturality"]
theorem canonicalSliceBaseNaturality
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
    (U : C)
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
      (@FU) (@chainU)) :
    (∀ K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _,
      PicardStackDiagram.IsEquivalence
        ((canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign FU chainU
          hAssignU).comparison K)) ∧
    (∀ {K L : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
        (g : K ⟶ L),
      (((chain g).reindex (Over.forget U).op).comp
        ((canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign FU chainU
          hAssignU).comparison L)).IsIsomorphic
        (((canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign FU chainU
          hAssignU).comparison K).comp
          ((canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign FU chainU
            hAssignU).chain
            ((restrictComplexes[J, U, AddCommGrpCat.{w}]).map g)))) := by
  let s := canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign FU chainU
    hAssignU
  have hnatAll := s.naturality
  rw [PicardStackDiagram.isNaturalRestriction_def] at hnatAll
  refine ⟨fun K => ?_, fun {K L} g => ?_⟩
  · exact hnatAll.1 K
  · have hnat := hnatAll.2 ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).map g)
    have hf' : s.factors.inv.app K ≫
          s.restrict.map ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).map g) ≫
          s.factors.hom.app L =
        (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).map
          ((restrictComplexes[J, U, AddCommGrpCat.{w}]).map g) :=
      CategoryTheory.NatIso.naturality_1 s.factors g
    rw [hf'] at hnat
    have h1 := PicardStackMorphism.IsIsomorphic.reindex (Over.forget U).op
      (PicardStackMorphism.IsIsomorphic.symm (hAssign.2.2.1 g))
    have h1' := PicardStackMorphism.IsIsomorphic.comp h1
      (PicardStackMorphism.IsIsomorphic.refl (s.comparison L))
    have h2 := PicardStackMorphism.IsIsomorphic.comp
      (PicardStackMorphism.IsIsomorphic.refl (s.comparison K))
      (s.assignment.2.2.1 ((restrictComplexes[J, U, AddCommGrpCat.{w}]).map g))
    exact PicardStackMorphism.IsIsomorphic.trans h1'
      (PicardStackMorphism.IsIsomorphic.trans hnat h2)

end AbelianSheaves

end HodgeAtoms.Stack
