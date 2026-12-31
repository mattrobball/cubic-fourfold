module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_extension
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_underlying.square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_underlying
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.restriction_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_data_existence_generic_build

@[expose] public section

universe u v w u₁ v₁ u₂ v₂

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section ScalarData

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) [hM : Abelian (SheafOfModules.{w} O)]
  [HasDerivedCategory (SheafOfModules.{w} O)]

set_option quotPrecheck false in
local notation "CategoryTheory.Functor.mapHomologicalComplex(" F ", " hF ")" =>
  (show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
    (letI : (F).PreservesZeroMorphisms := hF
     CategoryTheory.Functor.mapHomologicalComplex (F) (.up ℤ)))

local notation "H₀" => derivedPicardDiagram J

-- Read the arrow from the diagram so local zero instances for complex maps cannot change it.
set_option quotPrecheck false in
local notation "quotientTransition[" site ", " K "]" =>
  (show (derivedPicardDiagram site K).Transition from by
    change (PicardStackDiagram.ofArrow site _).Transition
    exact @quotientPicardRestriction _ _ site _ _ _)

set_option quotPrecheck false in
set_option hygiene false in
local notation "h₀" =>
  (fun K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ =>
    quotientTransition[J, K])
local notation "W" => SheafOfModules.toSheaf O
set_option quotPrecheck false in
local notation "pure" => (multiplicativeScalarRestrictionSection O.obj).toFunctor

section Slice

variable (U : C)
  [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  [hMU : Abelian (SheafOfModules.{w} (O.over U))]
  [HasDerivedCategory (SheafOfModules.{w} (O.over U))]

-- The transports match the zero morphisms used by derived localization.
set_option quotPrecheck false in
local notation "restrictComplexes[" J' "," X "," A "]" =>
  HodgeAtoms.Stack.overPullbackCochainComplex J' X A

set_option quotPrecheck false in
local notation "pureU" => (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor
set_option quotPrecheck false in
local notation "k" => (Over.forget U).op
local notation "kₛ" => Grothendieck.pre (scalarMonoids O.obj) k


/-- In an assignment of quotient pushforwards to arrows, the value at an arrow between equal,
differently presented objects is a quotient pushforward of the truncated arrow. -/
private theorem exists_chain_pushforward {D : Type u₁} [Category.{v₁} D]
    (J' : GrothendieckTopology D) [∀ U : D, HasWeakSheafify (J'.over U) (Type w)]
    [∀ U : D, (J'.over U).WEqualsLocallyBijective (Type w)]
    [Abelian (Sheaf J' AddCommGrpCat.{w})]
    {ι : Type u₂} [Category.{v₂} ι] (T : ι ⥤ Arrow (Sheaf J' AddCommGrpCat.{w}))
    {H : ι → PicardStackDiagram.{u₁, v₁, max u₁ v₁ (w + 1), max u₁ v₁ w} Dᵒᵖ}
    {h : ∀ K, (H K).Transition}
    (chain : ∀ {K L : ι}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (hchain : ∀ {K L : ι} (f : K ⟶ L),
      ∃ g : (PicardStackDiagram.ofArrow J' (T.obj K)).Hom (PicardStackDiagram.ofArrow J' (T.obj L))
          (quotientPicardRestriction J' (T.obj K)) (quotientPicardRestriction J' (T.obj L)),
        IsAdditiveQuotientPushforward J' (T.map f) g ∧ HEq (chain f) g)
    {K K' L L' : ι} (m' : K' ⟶ L') (hK : K = K') (hL : L = L') :
    ∃ x : (H K).Hom (H L) (h K) (h L), HEq x (chain m') ∧
      ∃ g : (PicardStackDiagram.ofArrow J' (T.obj K')).Hom
          (PicardStackDiagram.ofArrow J' (T.obj L'))
          (quotientPicardRestriction J' (T.obj K')) (quotientPicardRestriction J' (T.obj L')),
        IsAdditiveQuotientPushforward J' (T.map m') g ∧ HEq x g := by
  subst hK hL
  obtain ⟨g, hg, hc⟩ := hchain m'
  exact ⟨chain m', HEq.rfl, g, hg, hc⟩

section

attribute [local instance] instPreadditiveSheafOfModules_hodgeAtoms
  instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms

set_option allowUnsafeReducibility true in
attribute [local irreducible] quotientPicardMonoidal quotientPicardSymmetric
  quotientPicardRestriction transportedGoodTruncationArrow in
set_option backward.isDefEq.respectTransparency false in
/-- The underlying slice square holds when, for each complex, the comparisons themselves form a
restriction square. -/
private theorem isUnderlyingSliceSquare_of_forall
    {F : PicardStackDiagram.LocalizedMaps H₀ h₀
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (D : DerivedPicardScalarData J O (@F)) (b : DerivedPicardSliceData J U (@F))
    (DU : DerivedPicardScalarData (J.over U) (O.over U) (@b.map))
    (hR : @Functor.PreservesZeroMorphisms _ _ _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
      (SheafOfModules.overFunctor O U))
    (changeComplex : CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero) ⋙
        restrictComplexes[J, U, AddCommGrpCat.{w}] ≅
      CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
        CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), DU.forgetZero))
    (η : ∀ K, ((D.extension.diagram K).reindex kₛ).Hom
      (DU.extension.diagram ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K))
      (PicardStackDiagram.reindexTransition kₛ (D.extension.transition K))
      (DU.extension.transition ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K)))
    (h : ∀ K, ∀ T : @CochainComplex (Sheaf (J.over U) AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) ℤ _ _ ⥤
          Arrow (Sheaf (J.over U) AddCommGrpCat.{w}),
      T = transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive) →
      ∀ {H₃ : PicardStackDiagram Cᵒᵖ} {h₃ : H₃.Transition}
        {He Hf : PicardStackDiagram (Over U)ᵒᵖ} {he : He.Transition} {hf : Hf.Transition}
        (cK : ((D.extension.diagram K).reindex pure).Hom H₃
          (PicardStackDiagram.reindexTransition pure (D.extension.transition K)) h₃)
        (cU : ((DU.extension.diagram ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K)).reindex pureU).Hom Hf
          (PicardStackDiagram.reindexTransition pureU (DU.extension.transition ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K))) hf)
        (q : (H₃.reindex (Over.forget U).op).Hom He
          (PicardStackDiagram.reindexTransition (Over.forget U).op h₃) he)
        (chg : He.Hom Hf he hf),
      HEq cK (D.compare K) → HEq cU (DU.compare ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K)) →
      HEq q (b.comparison ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K)) →
      (⟨H₃, h₃⟩ : Σ P : PicardStackDiagram Cᵒᵖ, P.Transition) =
        ⟨PicardStackDiagram.ofArrow J ((transportedGoodTruncationArrow
            (A := Sheaf J AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K)),
          quotientPicardRestriction J _⟩ →
      (⟨He, he⟩ : Σ P : PicardStackDiagram (Over U)ᵒᵖ, P.Transition) =
        ⟨PicardStackDiagram.ofArrow (J.over U) (T.obj ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero) ⋙
          restrictComplexes[J, U, AddCommGrpCat.{w}]).obj K)),
          quotientPicardRestriction (J.over U) (T.obj ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero) ⋙
          restrictComplexes[J, U, AddCommGrpCat.{w}]).obj K))⟩ →
      (⟨Hf, hf⟩ : Σ P : PicardStackDiagram (Over U)ᵒᵖ, P.Transition) =
        ⟨PicardStackDiagram.ofArrow (J.over U) (T.obj ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), DU.forgetZero)).obj K)),
          quotientPicardRestriction (J.over U) (T.obj ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), DU.forgetZero)).obj K))⟩ →
      (∃ gχ : (PicardStackDiagram.ofArrow (J.over U) (T.obj ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero) ⋙
          restrictComplexes[J, U, AddCommGrpCat.{w}]).obj K))).Hom
          (PicardStackDiagram.ofArrow (J.over U) (T.obj ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), DU.forgetZero)).obj K)))
          (quotientPicardRestriction (J.over U) (T.obj ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero) ⋙
          restrictComplexes[J, U, AddCommGrpCat.{w}]).obj K)))
          (quotientPicardRestriction (J.over U) (T.obj ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), DU.forgetZero)).obj K))),
        IsAdditiveQuotientPushforward (J.over U) (T.map (changeComplex.hom.app K)) gχ ∧
          HEq chg gχ) →
      PicardStackDiagram.IsRestrictionSquare (Over.forget U).op kₛ pure pureU
        (D.extension.diagram K) (DU.extension.diagram ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K)) H₃ He Hf (η K) cU cK q chg) :
    DerivedPicardScalarData.IsUnderlyingSliceSquare J O U (F := @F) D b DU hR changeComplex η := by
  refine ⟨fun K => ?_⟩
  obtain ⟨chg, hchg, hg⟩ := exists_chain_pushforward (J.over U) _ (@b.chain)
    (fun f => b.assignment.2.1 f) (changeComplex.hom.app K)
    (K := (restrictComplexes[J, U, AddCommGrpCat.{w}]).obj
      ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K))
    (L := (CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)),
      DU.forgetZero)).obj
        ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K))
    rfl rfl
  refine ⟨η K, DU.compare _, D.compare K, b.comparison _, chg, HEq.rfl, HEq.rfl, HEq.rfl,
    HEq.rfl, hchg, h K _ ?_ (D.compare K) (DU.compare _) (b.comparison _) chg HEq.rfl HEq.rfl
      HEq.rfl ?_ ?_ ?_ hg⟩
  · exact transportedGoodTruncationArrow_congr _ _ _ _ _ _ _
  · exact sigma_ofArrow_congr J ((transportedGoodTruncationArrow_zero_independent _ _ _).1 _)
  · exact sigma_ofArrow_congr (J.over U)
      ((transportedGoodTruncationArrow_zero_independent _ _ _).1 _)
  · exact sigma_ofArrow_congr (J.over U)
      ((transportedGoodTruncationArrow_zero_independent _ _ _).1 _)

end

set_option allowUnsafeReducibility true in
attribute [local irreducible] quotientPicardMonoidal quotientPicardSymmetric
  quotientPicardRestriction transportedGoodTruncationArrow in
attribute [-instance] SheafOfModules.instPreadditive
  ObjectProperty.instHasZeroMorphismsFullSubcategory Preadditive.fullSubcategory in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar slice equivalence, for coherent scalar Picard extensions on both sites,
an `O|_{C/U}`-linear truncation comparison, and a slice datum normalized against the
braided quotient slice transport (including its contracted-product section tensorator
law): an additive equivalence from each reindexed scalar diagram to the scalar
diagram of the restricted complex, natural on chain maps up to invertible monoidal
modification, with the fibre presentation and the underlying slice square. -/
@[blueprint "derived_picard_scalar_slice_equivalence"]
theorem derivedPicard_scalarSliceEquivalence
    {F : PicardStackDiagram.LocalizedMaps H₀ h₀
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (D : DerivedPicardScalarData J O (@F))
    (b : DerivedPicardSliceData J U (@F))
    (DU : DerivedPicardScalarData (J.over U) (O.over U) (@b.map)) :
    letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
    letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
    letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
    letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    ∀ (hcoh : CoherentScalarPicardExtension D.extension)
      (hcohU : CoherentScalarPicardExtension DU.extension)
      (hR : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (SheafOfModules.overFunctor O U))
      (changeComplex : CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero) ⋙
          restrictComplexes[J, U, AddCommGrpCat.{w}] ≅
        CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
          CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), DU.forgetZero))
      (truncation : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
          goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (W).mapArrow) ⋙
            (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
          CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
              goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙
              (SheafOfModules.toSheaf (O.over U)).mapArrow)))
      (hTruncLin : ∀ (K : @CochainComplex (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _)
        (V : Over U) (s : O.obj.obj (op V.left)),
        let dK := (letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
          goodTruncationArrow (SheafOfModules.{w} O)).obj K
        let dKU := (letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
          goodTruncationArrow (SheafOfModules.{w} (O.over U))).obj
            ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K)
        (∀ m : dK.left.val.obj (op V.left),
          ((truncation.hom.app K).left.hom.app (op V)).hom (s • m) =
            (show (O.over U).obj.obj (op V) from s) •
              (show dKU.left.val.obj (op V) from
                ((truncation.hom.app K).left.hom.app (op V)).hom m)) ∧
        (∀ m : dK.right.val.obj (op V.left),
          ((truncation.hom.app K).right.hom.app (op V)).hom (s • m) =
            (show (O.over U).obj.obj (op V) from s) •
              (show dKU.right.val.obj (op V) from
                ((truncation.hom.app K).right.hom.app (op V)).hom m)))
      (hNorm : ∀ K : @CochainComplex (SheafOfModules.{w} O) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _,
        ∃ (ηcan : ((PicardStackDiagram.ofArrow J
            ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
              ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K))).reindex
            (Over.forget U).op).Hom
          (PicardStackDiagram.ofArrow (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
              ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
                ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K))))
          (PicardStackDiagram.reindexTransition (Over.forget U).op
            (quotientPicardRestriction J
              ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
                ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K))))
          (quotientPicardRestriction (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
              ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
                ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K)))))
          (τcan : (PicardStackDiagram.ofArrow (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
              ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
                ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K)))).Hom
          (PicardStackDiagram.ofArrow (J.over U)
            ((transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)).obj
              ((restrictComplexes[J, U, AddCommGrpCat.{w}]).obj
                ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K))))
          (quotientPicardRestriction (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
              ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
                (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
                ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K))))
          (quotientPicardRestriction (J.over U)
            ((transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)).obj
              ((restrictComplexes[J, U, AddCommGrpCat.{w}]).obj
                ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K))))),
        quotientPicardSliceTensorLaw J U
          ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
            ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K)) ηcan ∧
        IsAdditiveQuotientPushforward (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map (D.truncation.inv.app K) ≫
            truncation.hom.app K ≫
            DU.truncation.hom.app
              ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K) ≫
            (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
              (@Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive)).map
              (changeComplex.inv.app K)) τcan ∧
        HEq (b.comparison
          ((CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K))
          (ηcan.comp τcan)),
      ∃ (η : ∀ K, ((D.extension.diagram K).reindex kₛ).Hom
          (DU.extension.diagram
            ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K))
          (PicardStackDiagram.reindexTransition kₛ (D.extension.transition K))
          (DU.extension.transition
            ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K))),
        (∀ K, PicardStackDiagram.IsEquivalence (η K)) ∧
        (∀ {K L} (f : K ⟶ L),
          (((@D.extension.map K L
              ((DerivedCategory.Q (C := SheafOfModules.{w} O)).map f)).reindex kₛ).comp
              (η L)).IsIsomorphic
            ((η K).comp (@DU.extension.map
              ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K)
              ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj L)
              ((DerivedCategory.Q (C := SheafOfModules.{w} (O.over U))).map
                ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).map f))))) ∧
        ScalarPicardExtensionData.IsSliceFibrePresentation J O U
          (CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR))
          D.extension DU.extension truncation η ∧
        DerivedPicardScalarData.IsUnderlyingSliceSquare J O U (F := @F) D b DU hR changeComplex η := by
  intro hcoh hcohU hR changeComplex truncation hTruncLin hNorm
  have hmain :=
    exists_coherentScalarSliceEquivalence
    (CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR))
    hcoh hcohU truncation (fun K V s m => (hTruncLin K V.unop s).1 m)
    (fun K V s m => (hTruncLin K V.unop s).2 m)
  obtain ⟨η, h₁, h₂, h₃, h₄⟩ := hmain
  refine ⟨η, h₁, h₂, h₃,
    isUnderlyingSliceSquare_of_forall J O U D b DU hR changeComplex η
      fun K T hT H₃ h₃ He Hf he hf₀ cK cU₀ q chg hcK hcU₀ hq hH₃ hHe hHf hB => ?_⟩
  have hy := map_inv_app_comp_map_hom_app T changeComplex K
  subst hT
  have hK := h₄ K
  have hD := D.fromTruncation K
  have hDU :=
    DU.fromTruncation
    ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K)
  have hN := hNorm K
  refine hK.elim fun gt hK => hK.elim fun hgt hcmp => hD.elim fun sq hD => hD.elim fun f hD =>
    hD.elim fun g hD => hD.elim fun c hD => hD.elim fun hsq hD => hD.elim fun hf hD =>
    hD.elim fun hc hD => hD.elim fun hg hiso => hDU.elim fun sqU hDU => hDU.elim fun fU hDU =>
    hDU.elim fun gU hDU => hDU.elim fun cU hDU => hDU.elim fun hsqU hDU => hDU.elim fun hfU hDU =>
    hDU.elim fun hcU hDU => hDU.elim fun hgU hisoU => hN.elim fun ηcan hN => hN.elim fun τcan hN =>
    hN.elim fun hlaw hN => hN.elim fun hτ hb => hB.elim fun gχ hB => hB.elim fun hgχ hχ => ?_
  refine isRestrictionSquare_slice_of_heq (gt := gt) hgt (gτ := τcan) hτ ?_ ?_ ?_
    (D.truncation.hom_inv_id_app K) ?_ ?_ ?_
    hy ?_ ?_ ?_
    (g := g) hg ?_ ?_ hsq (gU := gU) hgU ?_ ?_ hsqU (gχ := gχ) hgχ ?_ ?_ ?_ ?_ ?_ ?_
    hχ (quotientPicardSliceTensorLaw_restriction J U _) hlaw ?_ hb
    hf hiso (hc.trans hcK.symm) hfU hisoU (hcU.trans hcU₀.symm) hcmp
  · rfl
  · rfl
  · exact HEq.rfl
  · rfl
  · rfl
  · exact HEq.rfl
  · rfl
  · rfl
  · exact HEq.rfl
  · rfl
  · exact (transportedGoodTruncationArrow_zero_independent _ _ _).1 _
  · rfl
  · exact (transportedGoodTruncationArrow_zero_independent _ _ _).1 _
  · exact (transportedGoodTruncationArrow_zero_independent _ _ _).1 _
  · exact (transportedGoodTruncationArrow_zero_independent _ _ _).1 _
  · exact (transportedGoodTruncationArrow_zero_independent _ _ _).2 _
  · exact hH₃.trans (sigma_ofArrow_congr J
      ((transportedGoodTruncationArrow_zero_independent _ _ _).1 _))
  · exact hHe
  · exact hHf.trans (sigma_ofArrow_congr (J.over U)
      ((transportedGoodTruncationArrow_zero_independent _ _ _).1 _))
  · exact hq.trans HEq.rfl

end Slice

end ScalarData

end HodgeAtoms.Stack
