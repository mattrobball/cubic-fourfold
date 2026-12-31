module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_slice_fibre_presentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

@[expose] public noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

set_option maxHeartbeats 60000

/-- A comparison on the scalar base lifts the one on the ordinary base if the
two routes agree after reindexing along the square with `ks ∘ p' = p ∘ k`. -/
@[no_expose] def PicardStackDiagram.IsRestrictionSquare {B B' S S' : Type*}
    [Category* B] [Category* B'] [Category* S] [Category* S']
    (k : B' ⥤ B) (ks : S' ⥤ S) (p : B ⥤ S) (p' : B' ⥤ S')
    (P : PicardStackDiagram S) (P' : PicardStackDiagram S')
    (Q : PicardStackDiagram B) (R T : PicardStackDiagram B')
    {hP : P.Transition} {hP' : P'.Transition} {hQ : Q.Transition}
    {hR : R.Transition} {hT : T.Transition}
    (a : (P.reindex ks).Hom P' (reindexTransition ks hP) hP')
    (b : (P'.reindex p').Hom T (reindexTransition p' hP') hT)
    (c : (P.reindex p).Hom Q (reindexTransition p hP) hQ)
    (d : (Q.reindex k).Hom R (reindexTransition k hQ) hR) (e : R.Hom T hR hT) : Prop :=
  ∃ (base : p' ⋙ ks = k ⋙ p)
    (direct : (P.reindex (k ⋙ p)).Hom T (reindexTransition (k ⋙ p) hP) hT),
    PicardStackDiagram.IsCompositeRestriction ks p'
      (P := P) (Q := P') (R := T) (S := T) a b PicardStackMorphism.id (base.symm ▸ direct) ∧
    PicardStackDiagram.IsCompositeRestriction p k
      (P := P) (Q := Q) (R := R) (S := T) c d e direct

section ScalarData

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) [hM : Abelian (SheafOfModules.{w} O)]
  [HasDerivedCategory (SheafOfModules.{w} O)]

local instance : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
local instance : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
  @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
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

set_option genInjectivity false in
set_option genSizeOf false in
set_option maxHeartbeats 180000 in
/-- The scalar Picard maps of module complexes lift the derived Picard maps of
the underlying abelian complexes, via the comparison of their good truncations. -/
@[blueprint "derived_picard_scalar_data"]
structure DerivedPicardScalarData
    (F : PicardStackDiagram.LocalizedMaps H₀ h₀
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj) where
  extension : ScalarPicardExtensionData
    (letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
       @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
     goodTruncationArrow (SheafOfModules.{w} O))
    (DerivedCategory.Q (C := SheafOfModules.{w} O))
  forgetZero : @Functor.PreservesZeroMorphisms _ _ _ _
    (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
    (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) W
  forgetDerived : DerivedCategory (SheafOfModules.{w} O) ⥤
    DerivedCategory (Sheaf J AddCommGrpCat.{w})
  factors : (DerivedCategory.Q (C := SheafOfModules.{w} O)) ⋙ forgetDerived ≅ CategoryTheory.Functor.mapHomologicalComplex(W, forgetZero) ⋙ (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w}))
  truncation : (letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
    goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (W).mapArrow ≅
      CategoryTheory.Functor.mapHomologicalComplex(W, forgetZero) ⋙
        transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
  compare (K : @CochainComplex (SheafOfModules.{w} O) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _) :
    ((extension.diagram K).reindex pure).Hom (H₀ ((CategoryTheory.Functor.mapHomologicalComplex(W, forgetZero)).obj K))
      (PicardStackDiagram.reindexTransition pure (extension.transition K))
      (h₀ ((CategoryTheory.Functor.mapHomologicalComplex(W, forgetZero)).obj K))
  compareIsEquivalence (K : @CochainComplex (SheafOfModules.{w} O) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _) :
    PicardStackDiagram.IsEquivalence (compare K)

  fromTruncation (K : @CochainComplex (SheafOfModules.{w} O) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _) :
    let d := (W).mapArrow.obj ((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
      goodTruncationArrow (SheafOfModules.{w} O)).obj K)
    let e := (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
      ((CategoryTheory.Functor.mapHomologicalComplex(W, forgetZero)).obj K)
    let P := (extension.diagram K).reindex pure
    let Q := PicardStackDiagram.ofArrow J d
    let R := PicardStackDiagram.ofArrow J e
    let hP := PicardStackDiagram.reindexTransition pure (extension.transition K)
    let hQ := quotientPicardRestriction J d
    let hR := quotientPicardRestriction J e
    ∃ (sq : d ⟶ e) (f : P.Hom Q hP hQ) (g : Q.Hom R hQ hR) (h : P.Hom R hP hR),
      HEq sq (truncation.hom.app K) ∧
      HEq f (extension.comparison K) ∧ HEq h (compare K) ∧
      IsAdditiveQuotientPushforward J (d := d) (e := e) sq g ∧
      h.IsIsomorphic (f.comp g)
  naturalOnUnderlying :
    let Q := DerivedCategory.Q (C := SheafOfModules.{w} O)
    let Q' := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})
    let R := CategoryTheory.Functor.mapHomologicalComplex(W, forgetZero)
    let H := extension.diagram
    let H' := H₀
    let h := extension.transition
    ∃ (G : PicardStackDiagram.LocalizedMaps H h Q.obj)
      (G' : PicardStackDiagram.LocalizedMaps H' h₀ Q'.obj)
      (η : ∀ K, ((H K).reindex pure).Hom (H' (R.obj K))
        (PicardStackDiagram.reindexTransition pure (h K)) (h₀ (R.obj K))),
      HEq (@G) (@extension.map) ∧ HEq (@G') (@F) ∧
        (∀ K, HEq (η K) (compare K)) ∧
        PicardStackDiagram.IsNaturalRestriction pure R forgetDerived
          (Q := Q) (Q' := Q') factors (H := H) (H' := H') (h := h) (h' := h₀) (@G) (@G') η

section Slice

variable (U : C)
  [Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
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

set_option genInjectivity false in
set_option genSizeOf false in
set_option maxHeartbeats 150000 in
/-- This structure records the compatibility condition on the underlying slice:
for each complex, the supplied scalar and additive comparisons and the map induced
by the change-of-complex isomorphism must form the restriction square. -/
structure DerivedPicardScalarData.IsUnderlyingSliceSquare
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
      (DU.extension.transition ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K))) :
    Prop where
  commutes :
    ∀ K,
      let Kᵤ := (CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K
      let Kₐ := (CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero)).obj K
      let Kₜ := (CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.toSheaf (O.over U)), DU.forgetZero)).obj Kᵤ
      let L := (restrictComplexes[J, U, AddCommGrpCat.{w}]).obj Kₐ
      let T := derivedPicardDiagram (J.over U) Kₜ
      let P := D.extension.diagram K
      let P' := DU.extension.diagram Kᵤ
      let Q := H₀ Kₐ
      let B := derivedPicardDiagram (J.over U) L
      let hP := D.extension.transition K
      let hP' := DU.extension.transition Kᵤ
      let hQ := h₀ Kₐ
      let hB := quotientTransition[J.over U, L]
      let hT := quotientTransition[J.over U, Kₜ]
      ∃ (firstScalar : (P.reindex kₛ).Hom P' (PicardStackDiagram.reindexTransition kₛ hP) hP')
        (secondScalar : (P'.reindex pureU).Hom T
          (PicardStackDiagram.reindexTransition pureU hP') hT)
        (first : (P.reindex pure).Hom Q (PicardStackDiagram.reindexTransition pure hP) hQ)
        (second : (Q.reindex k).Hom B (PicardStackDiagram.reindexTransition k hQ) hB)
        (change : B.Hom T hB hT),
        HEq firstScalar (η K) ∧ HEq secondScalar (DU.compare Kᵤ) ∧
        HEq first (D.compare K) ∧ HEq second (b.comparison Kₐ) ∧
        HEq change (b.chain (changeComplex.hom.app K)) ∧
        PicardStackDiagram.IsRestrictionSquare k kₛ pure pureU P P' Q B T
          firstScalar secondScalar first second change

/-- Restriction on the scalar base is an equivalence natural on derived maps.
On each fibre it is induced by transport of quotient torsors to the iterated slice and
pushforward along the comparison of truncated arrows. On pure restrictions it agrees
with the additive slice comparison after the change of complex. -/
@[no_expose]
def DerivedPicardScalarData.IsCompatibleOnSlice
    {F : PicardStackDiagram.LocalizedMaps H₀ h₀
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (D : DerivedPicardScalarData J O (@F))
    (b : DerivedPicardSliceData J U (@F))
    (DU : DerivedPicardScalarData (J.over U) (O.over U) (@b.map)) : Prop :=
  let R := SheafOfModules.overFunctor O U
  let Q := DerivedCategory.Q (C := SheafOfModules.{w} O)
  let QU := DerivedCategory.Q (C := SheafOfModules.{w} (O.over U))
  let WU := SheafOfModules.toSheaf (O.over U)
  let A := J.overPullback AddCommGrpCat.{w} U
  let T := (letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
    goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (W).mapArrow
  let TU := (letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
    goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙ WU.mapArrow
  ∃ (hR : @Functor.PreservesZeroMorphisms _ _ _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive) R)
    (RD : DerivedCategory (SheafOfModules.{w} O) ⥤ DerivedCategory (SheafOfModules.{w} (O.over U)))
    (e : Q ⋙ RD ≅ CategoryTheory.Functor.mapHomologicalComplex(R, hR) ⋙ QU)
    (changeComplex : CategoryTheory.Functor.mapHomologicalComplex(W, D.forgetZero) ⋙
        restrictComplexes[J, U, AddCommGrpCat.{w}] ≅
      CategoryTheory.Functor.mapHomologicalComplex(R, hR) ⋙ CategoryTheory.Functor.mapHomologicalComplex(WU, DU.forgetZero))
    (truncation : T ⋙ A.mapArrow ≅ CategoryTheory.Functor.mapHomologicalComplex(R, hR) ⋙ TU)
    (η : ∀ K, ((D.extension.diagram K).reindex kₛ).Hom
      (DU.extension.diagram ((CategoryTheory.Functor.mapHomologicalComplex(R, hR)).obj K))
      (PicardStackDiagram.reindexTransition kₛ (D.extension.transition K))
      (DU.extension.transition ((CategoryTheory.Functor.mapHomologicalComplex(R, hR)).obj K))),
    PicardStackDiagram.IsNaturalRestriction kₛ (CategoryTheory.Functor.mapHomologicalComplex(R, hR)) RD
      (Q := Q) (Q' := QU) e (H := D.extension.diagram) (H' := DU.extension.diagram)
      (h := D.extension.transition) (h' := DU.extension.transition)
      (@D.extension.map) (@DU.extension.map) η ∧
    ScalarPicardExtensionData.IsSliceFibrePresentation J O U
      (CategoryTheory.Functor.mapHomologicalComplex(R, hR))
      D.extension DU.extension truncation η ∧
    DerivedPicardScalarData.IsUnderlyingSliceSquare J O U (F := @F) D b DU hR changeComplex η

end Slice

end ScalarData

end HodgeAtoms.Stack
