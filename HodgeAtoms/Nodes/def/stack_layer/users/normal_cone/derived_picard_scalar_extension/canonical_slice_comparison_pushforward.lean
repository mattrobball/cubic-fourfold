module

public meta import HodgeAtoms.Blueprint.Attr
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


/-- The slice comparison attached to an isomorphism onto an arrow `e` is the restriction morphism
followed by the pushforward along the same map, read with values in an equal arrow. -/
private theorem heq_sliceComparison_of_eq (U : C) {d : Arrow (Sheaf J AddCommGrpCat.{w})}
    {e e' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    (i : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d ≅ e) (h : e = e')
    (c : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d ⟶ e') (hc : HEq c i.hom) :
    HEq (quotientPicardSliceComparison J U i)
      ((quotientPicardSliceRestriction J U d).comp (additiveQuotientPushforward (J.over U) c)) := by
  subst h
  obtain rfl := eq_of_heq hc
  exact heq_of_eq (quotientPicardSliceComparison_def J U i)

/-- The slice comparison attached to the good truncation isomorphism does not depend on the zero
morphisms used to form the truncations: it is the restriction morphism followed by the pushforward
along any arrow equal to the component of the isomorphism. -/
private theorem sliceComparison_pushforward_of_eq (U : C)
    (zJ : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}))
    (hKJ : @HasKernels (Sheaf J AddCommGrpCat.{w}) _ zJ)
    (hCJ : @HasCokernels (Sheaf J AddCommGrpCat.{w}) _ zJ)
    (zU : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}))
    (hKU : @HasKernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU)
    (hCU : @HasCokernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU)
    (zJ' : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}))
    (hKJ' : @HasKernels (Sheaf J AddCommGrpCat.{w}) _ zJ')
    (hCJ' : @HasCokernels (Sheaf J AddCommGrpCat.{w}) _ zJ')
    (zU' : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}))
    (hKU' : @HasKernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU')
    (hCU' : @HasCokernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU')
    (hzJ : zJ = zJ') (hzU : zU = zU')
    (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _)
    (c : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
        ((@transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) zJ' hKJ' hCJ').obj K) ⟶
      (@transportedGoodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) zU' hKU' hCU').obj
        ((overPullbackCochainComplex J U AddCommGrpCat.{w}).obj K))
    (hc : c = (@overPullbackGoodTruncationIso _ _ J U hA (hSlice U) _ _ zJ' hKJ' hCJ' zU' hKU'
      hCU').hom.app K) :
    HEq (quotientPicardSliceComparison J U
      (d := (@transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) zJ hKJ hCJ).obj K)
      (Iso.app (F := @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) zJ hKJ hCJ ⋙
          (J.overPullback AddCommGrpCat.{w} U).mapArrow)
        (G := overPullbackCochainComplex J U AddCommGrpCat.{w} ⋙
          @transportedGoodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _
            (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) zU hKU hCU)
        (@overPullbackGoodTruncationIso _ _ J U hA (hSlice U) _ _ zJ hKJ hCJ zU hKU hCU) K))
      ((quotientPicardSliceRestriction J U
        ((@transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _
            _ hA.toPreadditive) zJ' hKJ' hCJ').obj K)).comp
        (additiveQuotientPushforward (J.over U) c)) := by
  subst hzJ hzU hc
  refine heq_sliceComparison_of_eq J U _ ?_ _ ?_
  · exact Functor.comp_obj _ _ _
  · exact heq_of_eq (Iso.app_hom _ _).symm

/-- The same statement with the source zero morphisms as instance arguments. -/
private theorem heq_sliceComparison_pushforward_cls (U : C)
    [zJ : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w})]
    [hKJ : @HasKernels (Sheaf J AddCommGrpCat.{w}) _ zJ]
    [hCJ : @HasCokernels (Sheaf J AddCommGrpCat.{w}) _ zJ]
    [zU : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w})]
    [hKU : @HasKernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU]
    [hCU : @HasCokernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU]
    (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _)
    (c : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
        ((@transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) _ _).obj K) ⟶
      (@transportedGoodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) _ _).obj
        ((overPullbackCochainComplex J U AddCommGrpCat.{w}).obj K))
    (hc : c = (@overPullbackGoodTruncationIso _ _ J U hA (hSlice U) _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) _ _).hom.app K)
    {β : Type (max u v (w + 1))} (x : β)
    (hx : HEq x (quotientPicardSliceComparison J U
      (d := (@transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) zJ hKJ hCJ).obj K)
      (Iso.app (F := @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) zJ hKJ hCJ ⋙
          (J.overPullback AddCommGrpCat.{w} U).mapArrow)
        (G := overPullbackCochainComplex J U AddCommGrpCat.{w} ⋙
          @transportedGoodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _
            (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) zU hKU hCU)
        (@overPullbackGoodTruncationIso _ _ J U hA (hSlice U) _ _ zJ hKJ hCJ zU hKU hCU) K))) :
    HEq x ((quotientPicardSliceRestriction J U
        ((@transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) _ _).obj K)).comp
      (additiveQuotientPushforward (J.over U) c)) :=
  hx.trans (sliceComparison_pushforward_of_eq J U zJ hKJ hCJ zU hKU hCU
    (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive) _ _ (Subsingleton.elim
      _ _) (Subsingleton.elim _ _) K c hc)

/-- The comparison field of the canonical slice data is the restriction morphism followed by the
pushforward along any arrow equal to the component of the good truncation isomorphism, for the
zero morphisms of the given abelian structures. -/
theorem canonicalDerivedPicardSliceData_comparison_pushforward (U : C)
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
      (@FU) (@chainU)) :
    letI zJ : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    letI zU : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
    ∀ (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ zJ ℤ _ _)
      (c : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
          ((@transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ zJ zJ _ _).obj K) ⟶
        (@transportedGoodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU zU _ _).obj
          ((overPullbackCochainComplex J U AddCommGrpCat.{w}).obj K)),
      c = (@overPullbackGoodTruncationIso _ _ J U hA (hSlice U) _ _ zJ _ _ zU _ _).hom.app K →
      HEq ((canonicalDerivedPicardSliceData J U (F := @F) (@chain) hAssign FU chainU
          hAssignU).comparison K)
        ((quotientPicardSliceRestriction J U
          ((@transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ zJ zJ _ _).obj K)).comp
          (additiveQuotientPushforward (J.over U) c)) := by
  intro K c hc
  exact heq_sliceComparison_pushforward_cls J U K c hc _
    (canonicalDerivedPicardSliceData_comparison J U (@chain) hAssign FU chainU hAssignU K)


end AbelianSheaves

end HodgeAtoms.Stack
