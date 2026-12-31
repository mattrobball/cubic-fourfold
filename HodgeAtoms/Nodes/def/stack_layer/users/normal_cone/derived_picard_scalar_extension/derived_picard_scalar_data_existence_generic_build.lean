module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_localize_chain.picard_localized_chain_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.truncation_iso_picard_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_pushforward_functor_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_diagram
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsNaturalRestriction.api
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

public section


universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe ux vx

section GenericChain

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} [hM : Abelian (SheafOfModules.{w} O)]
  [HasDerivedCategory (SheafOfModules.{w} O)]
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
  [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  {Tmod : @CochainComplex (SheafOfModules.{w} O) _
    (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
    Arrow (SheafOfModules.{w} O)}
  (E : ScalarPicardExtensionData Tmod
    (DerivedCategory.Q (C := SheafOfModules.{w} O)))
  {T' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
    (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
    Arrow (Sheaf J AddCommGrpCat.{w})}
  {Rgen : @CochainComplex (SheafOfModules.{w} O) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
    @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
  {F' : PicardStackDiagram.LocalizedMaps
    (fun K => PicardStackDiagram.ofArrow J (T'.obj K))
    (fun K => quotientPicardRestriction J (T'.obj K))
    (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
  {chain' : ∀ {K L}, (K ⟶ L) →
    ((fun K => PicardStackDiagram.ofArrow J (T'.obj K)) K).Hom
      ((fun K => PicardStackDiagram.ofArrow J (T'.obj K)) L)
      ((fun K => quotientPicardRestriction J (T'.obj K)) K)
      ((fun K => quotientPicardRestriction J (T'.obj K)) L)}
  (Etrunc : Tmod ⋙ (SheafOfModules.toSheaf.{w} O).mapArrow ≅ Rgen ⋙ T')
  {K L : @CochainComplex (SheafOfModules.{w} O) _
    (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _} (f : K ⟶ L)
  {T0 : ∀ K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
    (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _,
    (derivedPicardDiagram J K).Transition}
  [@CategoryTheory.Functor.Additive _ _ _ _ hM.toPreadditive hA.toPreadditive
    (SheafOfModules.toSheaf.{w} O)]
  [PreservesFiniteLimits (SheafOfModules.toSheaf.{w} O)]
  [PreservesFiniteColimits (SheafOfModules.toSheaf.{w} O)]

/-- Transport a diagram morphism across an equality of target diagrams and a
heterogeneous equality of transitions, at abstract diagrams. -/
private noncomputable def homTransport {B : Type*} [Category* B] {P Q Q' : PicardStackDiagram B}
    {hP : P.Transition} {hQ : Q.Transition} {hQ' : Q'.Transition}
    (hQQ : Q = Q') (hh : HEq hQ hQ') (f : P.Hom Q hP hQ) : P.Hom Q' hP hQ' := by
  subst hQQ
  have h : hQ = hQ' := eq_of_heq hh
  subst h
  exact f

/-- Transport of the equivalence property across `homTransport`, at abstract
diagrams. -/
private theorem isEquivalence_homTransport {B : Type*} [Category* B]
    {P Q Q' : PicardStackDiagram B}
    {hP : P.Transition} {hQ : Q.Transition} {hQ' : Q'.Transition}
    (hQQ : Q = Q') (hh : HEq hQ hQ') {f : P.Hom Q hP hQ}
    (hf : PicardStackDiagram.IsEquivalence f) :
    PicardStackDiagram.IsEquivalence (homTransport hQQ hh f) := by
  subst hQQ
  have h : hQ = hQ' := eq_of_heq hh
  subst h
  exact hf

/-- A morphism is heterogeneous-equal to its transport, at abstract diagrams. -/
private theorem heq_homTransport {B : Type*} [Category* B]
    {P Q Q' : PicardStackDiagram B}
    {hP : P.Transition} {hQ : Q.Transition} {hQ' : Q'.Transition}
    (hQQ : Q = Q') (hh : HEq hQ hQ') (f : P.Hom Q hP hQ) :
    HEq f (homTransport hQQ hh f) := by
  subst hQQ
  have h : hQ = hQ' := eq_of_heq hh
  subst h
  exact HEq.rfl

attribute [local instance] instPreadditiveSheafOfModules_hodgeAtoms
  instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms

/-- The truncation square for the scalar comparison, with the comparison
given abstractly together with its heterogeneous equality to `η`. -/
private theorem fromTruncationOfCompare :
    ∀ {H' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ →
        PicardStackDiagram Cᵒᵖ}
      {h' : ∀ K, (H' K).Transition}
      {T' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf J AddCommGrpCat.{w})}
      (hH' : H' = derivedPicardDiagram J)
      (hH'' : HEq h' T0)
      (hT0 : T0 = fun K => (show (derivedPicardDiagram J K).Transition from
        @quotientPicardRestriction _ _ J _ _ _))
      {Rgen : @CochainComplex (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
        @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
      (hZero : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ (@instPreadditiveSheafOfModules_hodgeAtoms C _ J O _))
        (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _)
        (SheafOfModules.toSheaf.{w} O))
      (hT : T' = @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _) _ _)
      (hR : Rgen =
        (letI : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ (@instPreadditiveSheafOfModules_hodgeAtoms C _ J O _))
          (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _)
          (SheafOfModules.toSheaf.{w} O) := hZero;
        @CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ (@instPreadditiveSheafOfModules_hodgeAtoms C _ J O _))
          (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _)
          (SheafOfModules.toSheaf.{w} O) _ (.up ℤ)))
      (hTmod : Tmod = @goodTruncationArrow (SheafOfModules.{w} O) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) _ _)
      (eTrunc : Tmod ⋙ (SheafOfModules.toSheaf.{w} O).mapArrow ≅ Rgen ⋙ T')
      (compare : ∀ K, ((E.diagram K).reindex
            (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
          (derivedPicardDiagram J (
      (letI : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ (@instPreadditiveSheafOfModules_hodgeAtoms C _ J O _))
          (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _)
          (SheafOfModules.toSheaf.{w} O) := hZero;
        @CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ (@instPreadditiveSheafOfModules_hodgeAtoms C _ J O _))
          (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _)
          (SheafOfModules.toSheaf.{w} O) _ (.up ℤ)).obj K))
          (PicardStackDiagram.reindexTransition
            (multiplicativeScalarRestrictionSection O.obj).toFunctor
            (E.transition K)) ((fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _))
        ((letI : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _
            (@Preadditive.preadditiveHasZeroMorphisms _ _ (@instPreadditiveSheafOfModules_hodgeAtoms C _ J O _))
            (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _)
            (SheafOfModules.toSheaf.{w} O) := hZero;
          @CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _
            (@Preadditive.preadditiveHasZeroMorphisms _ _ (@instPreadditiveSheafOfModules_hodgeAtoms C _ J O _))
            (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _)
            (SheafOfModules.toSheaf.{w} O) _ (.up ℤ)).obj K)))
      (hηHEq' : ∀ K, HEq (compare K) ((E.comparison K).comp
        (additiveQuotientPushforward J (eTrunc.app K).hom))),
      ∀ K,
        let d := (SheafOfModules.toSheaf.{w} O).mapArrow.obj
          ((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive;
            goodTruncationArrow (SheafOfModules.{w} O)).obj K)
        let e := (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
          ((show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
              (letI : ((SheafOfModules.toSheaf.{w} O).PreservesZeroMorphisms) := hZero;
                CategoryTheory.Functor.mapHomologicalComplex (SheafOfModules.toSheaf.{w} O) (.up ℤ))).obj K)
        let P := ((E.diagram K).reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor)
        let Q := PicardStackDiagram.ofArrow J d
        let R := PicardStackDiagram.ofArrow J e
        let hP := PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection O.obj).toFunctor (E.transition K)
        let hQ := quotientPicardRestriction J d
        let hR := quotientPicardRestriction J e
        ∃ (sq : d ⟶ e) (f : P.Hom Q hP hQ) (g : Q.Hom R hQ hR)
          (h : P.Hom R hP hR),
          HEq sq (eTrunc.hom.app K) ∧
          HEq f (E.comparison K) ∧ HEq h (compare K) ∧
          IsAdditiveQuotientPushforward J (d := d) (e := e) sq g ∧
          h.IsIsomorphic (f.comp g) := by
  intro H' h' T' hH' hH'' hT0 Rgen hZero hT hR hTmod eTrunc compare hηHEq'
  subst hH'
  have hh' : h' = T0 := eq_of_heq hH''
  subst hh'
  subst hT0
  subst hTmod
  subst hT
  subst hR
  intro K
  exact ⟨eTrunc.hom.app K, E.comparison K,
    additiveQuotientPushforward J (eTrunc.app K).hom,
    (E.comparison K).comp (additiveQuotientPushforward J (eTrunc.app K).hom),
    by congr 1, HEq.rfl, by
      convert (hηHEq' K).symm using 1 <;> congr 1,
    additiveQuotientPushforward_spec J _,
    PicardStackMorphism.IsIsomorphic.refl _⟩

/-- Naturality on underlying complexes, transported along `homTransport` of
the comparison. -/
private theorem isNaturalRestriction_homTransport :
    ∀ {H' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ →
        PicardStackDiagram Cᵒᵖ}
      {h' : ∀ K, (H' K).Transition}
      {Rgen : @CochainComplex (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
        @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
      {RD : DerivedCategory (SheafOfModules.{w} O) ⥤
        DerivedCategory (Sheaf J AddCommGrpCat.{w})}
      {F' : PicardStackDiagram.LocalizedMaps H' h'
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
      {chain' : ∀ {K L}, (K ⟶ L) → (H' K).Hom (H' L) (h' K) (h' L)}
      {F₀ : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
        (fun K => (show (derivedPicardDiagram J K).Transition from
          @quotientPicardRestriction _ _ J _ _ _))
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
      (hH' : H' = derivedPicardDiagram J)
      (hH'' : HEq h' T0)
      (hT0 : T0 = fun K => (show (derivedPicardDiagram J K).Transition from
        @quotientPicardRestriction _ _ J _ _ _))
      (hF : HEq (@F') (@F₀))
      (hZero : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (SheafOfModules.toSheaf.{w} O))
      (hR : Rgen =
        (letI : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ (@instPreadditiveSheafOfModules_hodgeAtoms C _ J O _))
          (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _)
          (SheafOfModules.toSheaf.{w} O) := hZero;
        @CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ (@instPreadditiveSheafOfModules_hodgeAtoms C _ J O _))
          (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _)
          (SheafOfModules.toSheaf.{w} O) _ (.up ℤ)))
      (hRD : RD = (SheafOfModules.toSheaf.{w} O).mapDerivedCategory)
      (eFact : (DerivedCategory.Q (C := SheafOfModules.{w} O)) ⋙ RD ≅
        Rgen ⋙ (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})))
      (η : ∀ K, ((E.diagram K).reindex
            (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
          (H' (Rgen.obj K))
          (PicardStackDiagram.reindexTransition
            (multiplicativeScalarRestrictionSection O.obj).toFunctor
            (E.transition K)) (h' (Rgen.obj K)))
      (hh :       ∀ K, HEq (h' (Rgen.obj K)) ((fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)) (Rgen.obj K)))
      (hηNat : PicardStackDiagram.IsNaturalRestriction
        (multiplicativeScalarRestrictionSection O.obj).toFunctor Rgen RD
        (Q := DerivedCategory.Q (C := SheafOfModules.{w} O))
        (Q' := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) eFact
        (H := E.diagram) (H' := H') (h := E.transition) (h' := h')
        E.map F' η),
      PicardStackDiagram.IsNaturalRestriction
        (multiplicativeScalarRestrictionSection O.obj).toFunctor Rgen RD
        (Q := DerivedCategory.Q (C := SheafOfModules.{w} O))
        (Q' := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) eFact
        (H := E.diagram) (H' := derivedPicardDiagram J)
        (h := E.transition) (h' := (fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _))) (@E.map) (@F₀)
        (fun K => homTransport
          (Q' := derivedPicardDiagram J (Rgen.obj K))
          (hQ' := ((fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)) (Rgen.obj K))) (by rw [hH', hR]) (hh K) (η K)) := by
  intro H' h' Rgen RD F' chain' F₀ hH' hH'' hT0 hF hZero hR hRD eFact η hh hηNat
  subst hH'
  have hh' : h' = T0 := eq_of_heq hH''
  subst hh'
  subst hT0
  subst hR
  subst hRD
  have hFeq : (@F') = (@F₀) := eq_of_heq hF
  subst hFeq
  have hηNat2 := hηNat
  rw [PicardStackDiagram.isNaturalRestriction_def] at hηNat2
  rw [PicardStackDiagram.isNaturalRestriction_def]
  refine ⟨fun K => isEquivalence_homTransport rfl HEq.rfl (hηNat2.1 K), ?_⟩
  intro K L f
  have hf := hηNat2.2 f
  dsimp only at hf
  dsimp only
  convert hf using 1
  · rfl
  · congr 1
  · congr 1

/-- The comparison, its equivalence property and its heterogeneous equality
to the transported `η`, before substituting the generic functors. -/
private theorem compareOf :
    ∀ {H' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ →
        PicardStackDiagram Cᵒᵖ}
      {h' : ∀ K, (H' K).Transition}
      (hH' : H' = derivedPicardDiagram J)
      (hH'' : HEq h' T0)
      (hT0 : T0 = fun K => (show (derivedPicardDiagram J K).Transition from
        @quotientPicardRestriction _ _ J _ _ _))
      {Rgen : @CochainComplex (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
        @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
      (hZero : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (SheafOfModules.toSheaf.{w} O))
      (hR : Rgen =
        (show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
          (letI : ((SheafOfModules.toSheaf.{w} O).PreservesZeroMorphisms) := hZero;
            CategoryTheory.Functor.mapHomologicalComplex (SheafOfModules.toSheaf.{w} O) (.up ℤ))))
      (η : ∀ K, ((E.diagram K).reindex
            (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
          (H' (Rgen.obj K))
          (PicardStackDiagram.reindexTransition
            (multiplicativeScalarRestrictionSection O.obj).toFunctor
            (E.transition K)) (h' (Rgen.obj K)))
      (hh : ∀ K, HEq (h' (Rgen.obj K)) ((fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)) (Rgen.obj K)))
      (hηEquiv : ∀ K, PicardStackDiagram.IsEquivalence (η K)),
      ∃ cmp : ∀ K, ((E.diagram K).reindex
            (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
          (derivedPicardDiagram J (Rgen.obj K))
          (PicardStackDiagram.reindexTransition
            (multiplicativeScalarRestrictionSection O.obj).toFunctor
            (E.transition K)) ((fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)) (Rgen.obj K)),
        (∀ K, PicardStackDiagram.IsEquivalence (cmp K)) ∧
        (∀ K, HEq (cmp K) (homTransport (by rw [hH']) (hh K) (η K))) := by
  intro H' h' hH' hH'' hT0 Rgen hZero hR η hh hηEquiv
  subst hH'
  exact ⟨fun K => homTransport rfl (hh K) (η K),
    fun K => isEquivalence_homTransport rfl (hh K) (hηEquiv K),
    fun K => HEq.rfl⟩

/-- The natural-on-underlying field, obtained from `isNaturalRestriction_homTransport`
before substituting the generic diagram, transition and functors, so every
argument matches syntactically. -/
private theorem naturalFieldOf :
    ∀ {H' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ →
        PicardStackDiagram Cᵒᵖ}
      {h' : ∀ K, (H' K).Transition}
      {Rgen : @CochainComplex (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
        @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
      {RD : DerivedCategory (SheafOfModules.{w} O) ⥤
        DerivedCategory (Sheaf J AddCommGrpCat.{w})}
      {F' : PicardStackDiagram.LocalizedMaps H' h'
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
      {chain' : ∀ {K L}, (K ⟶ L) → (H' K).Hom (H' L) (h' K) (h' L)}
      {F₀ : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
        (fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _))
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
      (hH' : H' = derivedPicardDiagram J)
      (hH'' : HEq h' T0)
      (hT0 : T0 = fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _))
      (hF : HEq (@F') (@F₀))
      (hZero : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (SheafOfModules.toSheaf.{w} O))
      (hR : Rgen =
        (show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
          (letI : ((SheafOfModules.toSheaf.{w} O).PreservesZeroMorphisms) := hZero;
            CategoryTheory.Functor.mapHomologicalComplex (SheafOfModules.toSheaf.{w} O) (.up ℤ))))
      (hRD : RD = (SheafOfModules.toSheaf.{w} O).mapDerivedCategory)
      (eFact : (DerivedCategory.Q (C := SheafOfModules.{w} O)) ⋙ RD ≅
        Rgen ⋙ (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})))
      (η : ∀ K, ((E.diagram K).reindex
            (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
          (H' (Rgen.obj K))
          (PicardStackDiagram.reindexTransition
            (multiplicativeScalarRestrictionSection O.obj).toFunctor
            (E.transition K)) (h' (Rgen.obj K)))
      (hh : ∀ K, HEq (h' (Rgen.obj K)) ((fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)) (Rgen.obj K)))
      (hηNat : PicardStackDiagram.IsNaturalRestriction
        (multiplicativeScalarRestrictionSection O.obj).toFunctor Rgen RD
        (Q := DerivedCategory.Q (C := SheafOfModules.{w} O))
        (Q' := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) eFact
        (H := E.diagram) (H' := H') (h := E.transition) (h' := h')
        E.map F' η)
      (cmp : ∀ K, ((E.diagram K).reindex
            (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
          (derivedPicardDiagram J (Rgen.obj K))
          (PicardStackDiagram.reindexTransition
            (multiplicativeScalarRestrictionSection O.obj).toFunctor
            (E.transition K)) ((fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)) (Rgen.obj K)))
      (hcmpHEq : ∀ K, HEq (cmp K) (homTransport (by rw [hH']) (hh K) (η K))),
      let Q := DerivedCategory.Q (C := SheafOfModules.{w} O)
      let Q' := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})
      let R := Rgen
      let H := E.diagram
      let H' := derivedPicardDiagram J
      let h := E.transition
      ∃ (G : PicardStackDiagram.LocalizedMaps H h Q.obj)
        (G' : PicardStackDiagram.LocalizedMaps H' (fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)) Q'.obj)
        (η' : ∀ K, ((H K).reindex
              (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
            (H' (R.obj K))
            (PicardStackDiagram.reindexTransition
              (multiplicativeScalarRestrictionSection O.obj).toFunctor
              (h K)) ((fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)) (R.obj K))),
        HEq (@G) (@E.map) ∧ HEq (@G') (@F₀) ∧
          (∀ K, HEq (η' K) (cmp K)) ∧
          PicardStackDiagram.IsNaturalRestriction
            (multiplicativeScalarRestrictionSection O.obj).toFunctor R RD
            (Q := Q) (Q' := Q') eFact
            (H := H) (H' := H') (h := h) (h' := (fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _))) (@G) (@G') η' := by
  intro H' h' Rgen RD F' chain' F₀ hH' hH'' hT0 hF hZero hR hRD eFact η hh hηNat cmp hcmpHEq
  subst hH'
  have hh' : h' = T0 := eq_of_heq hH''
  have hNat := isNaturalRestriction_homTransport J E (chain' := chain')
    (show derivedPicardDiagram J = derivedPicardDiagram J from rfl) hH'' hT0 hF hZero hR hRD
    eFact η hh hηNat
  subst hh'
  subst hT0
  subst hR
  subst hRD
  have hFeq : (@F') = (@F₀) := eq_of_heq hF
  subst hFeq
  exact ⟨@E.map, @F', fun K => homTransport rfl (hh K) (η K), HEq.rfl, HEq.rfl,
    fun K => (hcmpHEq K).symm, hNat⟩

/-- The from-truncation field, obtained from `fromTruncationOfCompare` before
substituting the generic diagram, transition and functors. -/
private theorem fromTruncationFieldOf :
    ∀ {H' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ →
        PicardStackDiagram Cᵒᵖ}
      {h' : ∀ K, (H' K).Transition}
      {T' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf J AddCommGrpCat.{w})}
      (hH' : H' = derivedPicardDiagram J)
      (hH'' : HEq h' T0)
      (hT0 : T0 = fun K => (show (derivedPicardDiagram J K).Transition from
        @quotientPicardRestriction _ _ J _ _ _))
      {Rgen : @CochainComplex (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
        @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
      (hZero : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (SheafOfModules.toSheaf.{w} O))
      (hT : T' = @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _) _ _)
      (hR : Rgen =
        (show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
          (letI : ((SheafOfModules.toSheaf.{w} O).PreservesZeroMorphisms) := hZero;
            CategoryTheory.Functor.mapHomologicalComplex (SheafOfModules.toSheaf.{w} O) (.up ℤ))))
      (hTmod : Tmod = @goodTruncationArrow (SheafOfModules.{w} O) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) _ _)
      (eTrunc : Tmod ⋙ (SheafOfModules.toSheaf.{w} O).mapArrow ≅ Rgen ⋙ T')
      (cmp : ∀ K, ((E.diagram K).reindex
            (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
          (derivedPicardDiagram J (Rgen.obj K))
          (PicardStackDiagram.reindexTransition
            (multiplicativeScalarRestrictionSection O.obj).toFunctor
            (E.transition K)) ((fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)) (Rgen.obj K)))
      (hηHEq' : ∀ K, HEq (cmp K) ((E.comparison K).comp
        (additiveQuotientPushforward J (eTrunc.app K).hom))),
      ∀ K,
        let d := (SheafOfModules.toSheaf.{w} O).mapArrow.obj
          ((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive;
            goodTruncationArrow (SheafOfModules.{w} O)).obj K)
        let e := (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)).obj
          ((show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
          (letI : ((SheafOfModules.toSheaf.{w} O).PreservesZeroMorphisms) := hZero;
            CategoryTheory.Functor.mapHomologicalComplex (SheafOfModules.toSheaf.{w} O) (.up ℤ))).obj K)
        let P := ((E.diagram K).reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor)
        let Q := PicardStackDiagram.ofArrow J d
        let R := PicardStackDiagram.ofArrow J e
        let hP := PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection O.obj).toFunctor (E.transition K)
        let hQ := quotientPicardRestriction J d
        let hR := quotientPicardRestriction J e
        ∃ (sq : d ⟶ e) (f : P.Hom Q hP hQ) (g : Q.Hom R hQ hR)
          (h : P.Hom R hP hR),
          HEq sq (eTrunc.hom.app K) ∧
          HEq f (E.comparison K) ∧ HEq h (cmp K) ∧
          IsAdditiveQuotientPushforward J (d := d) (e := e) sq g ∧
          h.IsIsomorphic (f.comp g) := by
  intro H' h' T' hH' hH'' hT0 Rgen hZero hT hR hTmod eTrunc cmp hηHEq'
  subst hH'
  have hh' : h' = T0 := eq_of_heq hH''
  subst hh'
  subst hT0
  subst hTmod
  subst hT
  subst hR
  with_reducible exact fromTruncationOfCompare J E rfl HEq.rfl rfl hZero rfl rfl rfl eTrunc cmp hηHEq'

/-- The from-truncation field for every functor equal to the good truncation. -/
private theorem fromTruncationFieldOfZero :
    ∀ {H' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ →
        PicardStackDiagram Cᵒᵖ}
      {h' : ∀ K, (H' K).Transition}
      {T' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf J AddCommGrpCat.{w})}
      (hH' : H' = derivedPicardDiagram J)
      (hH'' : HEq h' T0)
      (hT0 : T0 = fun K => (show (derivedPicardDiagram J K).Transition from
        @quotientPicardRestriction _ _ J _ _ _))
      {Rgen : @CochainComplex (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
        @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
      (hZero : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (SheafOfModules.toSheaf.{w} O))
      (hT : T' = @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _) _ _)
      (hR : Rgen =
        (show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
          (letI : ((SheafOfModules.toSheaf.{w} O).PreservesZeroMorphisms) := hZero;
            CategoryTheory.Functor.mapHomologicalComplex (SheafOfModules.toSheaf.{w} O) (.up ℤ))))
      (hTmod : Tmod = @goodTruncationArrow (SheafOfModules.{w} O) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) _ _)
      (eTrunc : Tmod ⋙ (SheafOfModules.toSheaf.{w} O).mapArrow ≅ Rgen ⋙ T')
      (cmp : ∀ K, ((E.diagram K).reindex
            (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
          (derivedPicardDiagram J (Rgen.obj K))
          (PicardStackDiagram.reindexTransition
            (multiplicativeScalarRestrictionSection O.obj).toFunctor
            (E.transition K)) ((fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)) (Rgen.obj K)))
      (hηHEq' : ∀ K, HEq (cmp K) ((E.comparison K).comp
        (additiveQuotientPushforward J (eTrunc.app K).hom))),
      ∀ (Tz : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
          Arrow (Sheaf J AddCommGrpCat.{w}))
        (_ : Tz = transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)),
      ∀ K,
        let d := (SheafOfModules.toSheaf.{w} O).mapArrow.obj
          ((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive;
            goodTruncationArrow (SheafOfModules.{w} O)).obj K)
        let e := Tz.obj
          ((show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
          (letI : ((SheafOfModules.toSheaf.{w} O).PreservesZeroMorphisms) := hZero;
            CategoryTheory.Functor.mapHomologicalComplex (SheafOfModules.toSheaf.{w} O) (.up ℤ))).obj K)
        let P := ((E.diagram K).reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor)
        let Q := PicardStackDiagram.ofArrow J d
        let R := PicardStackDiagram.ofArrow J e
        let hP := PicardStackDiagram.reindexTransition (multiplicativeScalarRestrictionSection O.obj).toFunctor (E.transition K)
        let hQ := quotientPicardRestriction J d
        let hR := quotientPicardRestriction J e
        ∃ (sq : d ⟶ e) (f : P.Hom Q hP hQ) (g : Q.Hom R hQ hR)
          (h : P.Hom R hP hR),
          HEq sq (eTrunc.hom.app K) ∧
          HEq f (E.comparison K) ∧ HEq h (cmp K) ∧
          IsAdditiveQuotientPushforward J (d := d) (e := e) sq g ∧
          h.IsIsomorphic (f.comp g) := by
  intro H' h' T' hH' hH'' hT0 Rgen hZero hT hR hTmod eTrunc cmp hηHEq' Tz hTz
  subst hTz
  exact fromTruncationFieldOf J E hH' hH'' hT0 hZero hT hR hTmod eTrunc cmp hηHEq'

/-- The good truncation does not depend on the choice of the zero morphisms used to form it. -/
theorem transportedGoodTruncationArrow_congr {A : Type*} [Category* A]
    (z z₁ z₂ : HasZeroMorphisms A) (k₁ : @HasKernels A _ z₁) (c₁ : @HasCokernels A _ z₁)
    (k₂ : @HasKernels A _ z₂) (c₂ : @HasCokernels A _ z₂) :
    @transportedGoodTruncationArrow A _ z z₁ k₁ c₁ =
      @transportedGoodTruncationArrow A _ z z₂ k₂ c₂ := by
  obtain rfl : z₁ = z₂ := Subsingleton.elim _ _
  rfl

set_option allowUnsafeReducibility true in
attribute [local irreducible] quotientPicardMonoidal quotientPicardSymmetric
  transportedGoodTruncationArrow

/-- Assembly of the scalar comparison data from generic comparison data: the
diagram, transition, truncation functor and complex functor are substituted by
their concrete forms, then the fields are filled by the supplied comparison,
its equivalence and naturality laws, and the truncation isomorphism. -/
theorem scalarDataBuild :
    ∀ {H' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ →
        PicardStackDiagram Cᵒᵖ}
      {h' : ∀ K, (H' K).Transition}
      {T' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf J AddCommGrpCat.{w})}
      (hH' : H' = derivedPicardDiagram J)
      (hH'' : HEq h' T0)
      (hT0 : T0 = fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _))
      {Rgen : @CochainComplex (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
        @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
      {RD : DerivedCategory (SheafOfModules.{w} O) ⥤
        DerivedCategory (Sheaf J AddCommGrpCat.{w})}
      {F' : PicardStackDiagram.LocalizedMaps H' h'
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
      {chain' : ∀ {K L}, (K ⟶ L) → (H' K).Hom (H' L) (h' K) (h' L)}
      {F₀ : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
        (fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _))
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
      (hF : HEq (@F') (@F₀))
      (hZero : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (SheafOfModules.toSheaf.{w} O))
      (hT : T' = @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _) _ _)
      (hR : Rgen =
        (show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
          (letI : ((SheafOfModules.toSheaf.{w} O).PreservesZeroMorphisms) := hZero;
            CategoryTheory.Functor.mapHomologicalComplex (SheafOfModules.toSheaf.{w} O) (.up ℤ))))
      (hRD : RD = (SheafOfModules.toSheaf.{w} O).mapDerivedCategory)
      (hTmod : Tmod = @goodTruncationArrow (SheafOfModules.{w} O) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) _ _)
      (eFact : (DerivedCategory.Q (C := SheafOfModules.{w} O)) ⋙ RD ≅
        Rgen ⋙ (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})))
      (eTrunc : Tmod ⋙ (SheafOfModules.toSheaf.{w} O).mapArrow ≅ Rgen ⋙ T')
      (η : ∀ K, ((E.diagram K).reindex
            (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
          (H' (Rgen.obj K))
          (PicardStackDiagram.reindexTransition
            (multiplicativeScalarRestrictionSection O.obj).toFunctor
            (E.transition K)) (h' (Rgen.obj K)))
      (hηEquiv : ∀ K, PicardStackDiagram.IsEquivalence (η K))
      (hηHEq : ∀ K, HEq (η K) ((E.comparison K).comp
        (additiveQuotientPushforward J (eTrunc.app K).hom)))
      (hηNat : PicardStackDiagram.IsNaturalRestriction
        (multiplicativeScalarRestrictionSection O.obj).toFunctor Rgen RD
        (Q := DerivedCategory.Q (C := SheafOfModules.{w} O))
        (Q' := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) eFact
        (H := E.diagram) (H' := H') (h := E.transition) (h' := h')
        E.map F' η),
      ∃ D : DerivedPicardScalarData J O (@F₀), HEq D.extension E := by
  intro H' h' T' hH' hH'' hT0 Rgen RD F' chain' F₀ hF hZero hT hR hRD hTmod eFact eTrunc η
    hηEquiv hηHEq hηNat
  subst hH'
  have hh' : h' = T0 := eq_of_heq hH''
  have hh : ∀ K, HEq (h' (Rgen.obj K)) ((fun K => (show (derivedPicardDiagram J K).Transition from by
        change (PicardStackDiagram.ofArrow J _).Transition
        exact @quotientPicardRestriction _ _ J _ _ _)) (Rgen.obj K)) := by
    intro K
    rw [hh', hT0] <;> exact HEq.rfl
  obtain ⟨hcmp1, hcmp2, hcmp3⟩ := compareOf J E (show derivedPicardDiagram J = derivedPicardDiagram J from rfl)
    hH'' hT0 hZero hR η hh hηEquiv
  subst hh'
  subst hT0
  subst hTmod
  subst hT
  subst hR
  subst hRD
  have hFeq : (@F') = (@F₀) := eq_of_heq hF
  subst hFeq
  refine ⟨DerivedPicardScalarData.mk (extension := E) (forgetZero := hZero)
      (forgetDerived := (SheafOfModules.toSheaf.{w} O).mapDerivedCategory)
      (factors := eFact) (truncation := eTrunc)
      (compare := by with_reducible exact hcmp1)
      (compareIsEquivalence := by with_reducible exact hcmp2)
      (fromTruncation := fromTruncationFieldOfZero J E
        (show derivedPicardDiagram J = derivedPicardDiagram J from rfl) HEq.rfl rfl hZero rfl rfl rfl
        eTrunc hcmp1
        (fun K => (hcmp3 K).trans ((heq_homTransport rfl (hh K) (η K)).symm.trans (hηHEq K)))
        _ (transportedGoodTruncationArrow_congr _ _ _ _ _ _ _))
      (naturalOnUnderlying := by with_reducible_and_instances exact naturalFieldOf J E (chain' := chain') (show derivedPicardDiagram J = derivedPicardDiagram J from rfl) HEq.rfl rfl HEq.rfl hZero rfl rfl eFact η hh hηNat hcmp1 hcmp3),
      HEq.rfl⟩

end GenericChain

end HodgeAtoms.Stack
