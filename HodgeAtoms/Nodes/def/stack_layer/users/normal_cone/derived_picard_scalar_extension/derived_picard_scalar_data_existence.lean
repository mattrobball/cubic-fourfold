module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_localize_chain.picard_localized_chain_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.truncation_iso_picard_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_pushforward_functor_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.slice_chain_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_diagram
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_data_existence_generic_nat
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_data_existence_generic_build
@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack


/-- Generic assembly of the scalar comparison from assignment data: with `H'`,
`h'` and `T'` as free variables, the Sigma equality substitutes `H'` and `h'`
by the `ofArrow` forms, so every type below matches syntactically. -/
private theorem scalarDataGenericKey
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {O : Sheaf J RingCat.{w}} [hM : Abelian (SheafOfModules.{w} O)]
    [HasDerivedCategory (SheafOfModules.{w} O)]
    [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
    [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
    (E : ScalarPicardExtensionData
      (@goodTruncationArrow (SheafOfModules.{w} O) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) _ _)
      (DerivedCategory.Q (C := SheafOfModules.{w} O))) :
    ∀ {H' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ →
        PicardStackDiagram Cᵒᵖ}
      {h' : ∀ K, (H' K).Transition}
      {T' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf J AddCommGrpCat.{w})}
      (hHT : ∀ K, (⟨H' K, h' K⟩ : Σ P, P.Transition) =
        ⟨PicardStackDiagram.ofArrow J (T'.obj K),
          quotientPicardRestriction J (T'.obj K)⟩)
      {Rgen : @CochainComplex (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
        @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
      {F' : PicardStackDiagram.LocalizedMaps H' h'
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
      {chain' : ∀ {K L}, (K ⟶ L) → (H' K).Hom (H' L) (h' K) (h' L)}
      (hSub1 : ∀ {K L} (f : K ⟶ L),
        let d := T'.obj K
        let e := T'.obj L
        ∃ g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
            (quotientPicardRestriction J d) (quotientPicardRestriction J e),
          IsAdditiveQuotientPushforward J (d := d) (e := e) (T'.map f) g ∧
            HEq (chain' f) g)
      (hSub2 : PicardStackDiagram.IsLocalizedAssignment H' h'
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) F' chain')
      (Etrunc : (@goodTruncationArrow (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) _ _) ⋙
          (SheafOfModules.toSheaf.{w} O).mapArrow ≅ Rgen ⋙ T'),
      ∃ η : ∀ K, ((E.diagram K).reindex
            (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
          (H' (Rgen.obj K))
          (PicardStackDiagram.reindexTransition
            (multiplicativeScalarRestrictionSection O.obj).toFunctor
            (E.transition K)) (h' (Rgen.obj K)),
        (∀ K, PicardStackDiagram.IsEquivalence (η K)) ∧
        (∀ K, HEq (η K) ((E.comparison K).comp
          (additiveQuotientPushforward J (Etrunc.app K).hom))) := by
  intro H' h' T' hHT
  have hH : H' = fun K => PicardStackDiagram.ofArrow J (T'.obj K) :=
    funext fun K => congrArg Sigma.fst (hHT K)
  subst hH
  have hh : ∀ K, h' K = quotientPicardRestriction J (T'.obj K) :=
    fun K => eq_of_heq (Sigma.ext_iff.mp (hHT K)).2
  have hhfun : h' = fun K => quotientPicardRestriction J (T'.obj K) :=
    funext hh
  subst hhfun
  intro Rgen F' chain' hSub1 hSub2 Etrunc
  have hEquiv : ∀ K, PicardStackDiagram.IsEquivalence
      ((E.comparison K).comp (additiveQuotientPushforward J (Etrunc.app K).hom)) :=
    fun K => picardStackDiagram_comp_isEquivalence (E.scalar K).isEquivalence
      (additiveQuotientPushforward_iso_isEquivalence J (Etrunc.app K))
  exact ⟨fun K => (E.comparison K).comp
    (additiveQuotientPushforward J (Etrunc.app K).hom), hEquiv,
    fun K => HEq.rfl⟩

/-- Scalar comparison data from an assignment, with the diagrams, the truncation functor and the
functor on complexes as free variables, so that each hypothesis has one written form. -/
private theorem scalarDataOfAssignment
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {O : Sheaf J RingCat.{w}} [hM : Abelian (SheafOfModules.{w} O)]
    [HasDerivedCategory (SheafOfModules.{w} O)]
    [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
    [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
    (E : ScalarPicardExtensionData
      (@goodTruncationArrow (SheafOfModules.{w} O) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) _ _)
      (DerivedCategory.Q (C := SheafOfModules.{w} O)))
    [@CategoryTheory.Functor.Additive _ _ _ _ hM.toPreadditive hA.toPreadditive
      (SheafOfModules.toSheaf.{w} O)]
    [PreservesFiniteLimits (SheafOfModules.toSheaf.{w} O)]
    [PreservesFiniteColimits (SheafOfModules.toSheaf.{w} O)] :
    ∀ {H' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ →
        PicardStackDiagram Cᵒᵖ}
      {h' : ∀ K, (H' K).Transition}
      {T' : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf J AddCommGrpCat.{w})}
      (hHT : ∀ K, (⟨H' K, h' K⟩ : Σ P, P.Transition) =
        ⟨PicardStackDiagram.ofArrow J (T'.obj K),
          quotientPicardRestriction J (T'.obj K)⟩)
      {Rgen : @CochainComplex (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _ ⥤
        @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
      {RD : DerivedCategory (SheafOfModules.{w} O) ⥤
        DerivedCategory (Sheaf J AddCommGrpCat.{w})}
      {F' : PicardStackDiagram.LocalizedMaps H' h'
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
      {chain' : ∀ {K L}, (K ⟶ L) → (H' K).Hom (H' L) (h' K) (h' L)}
      (hSub1 : ∀ {K L} (f : K ⟶ L),
        let d := T'.obj K
        let e := T'.obj L
        ∃ g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
            (quotientPicardRestriction J d) (quotientPicardRestriction J e),
          IsAdditiveQuotientPushforward J (d := d) (e := e) (T'.map f) g ∧
            HEq (chain' f) g)
      (hSub2 : PicardStackDiagram.IsLocalizedAssignment H' h'
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) F' chain')
      {F₀ : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
        (fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _))
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
      (hH' : H' = derivedPicardDiagram J)
      (hH'' : HEq h' (fun K => (show (derivedPicardDiagram J K).Transition from by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _)))
      (hF : HEq (@F') (@F₀))
      (hZero : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (SheafOfModules.toSheaf.{w} O))
      (hT : T' = @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
        (@instHasZeroMorphismsSheafAddCommGrpCat_hodgeAtoms C _ J _) _ _)
      (hR : Rgen =
        @CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
          (SheafOfModules.toSheaf.{w} O) hZero (.up ℤ))
      (hRD : RD = (SheafOfModules.toSheaf.{w} O).mapDerivedCategory)
      (Etrunc : (@goodTruncationArrow (SheafOfModules.{w} O) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) _ _) ⋙
          (SheafOfModules.toSheaf.{w} O).mapArrow ≅ Rgen ⋙ T')
      (eFact : (DerivedCategory.Q (C := SheafOfModules.{w} O)) ⋙ RD ≅
        Rgen ⋙ (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w}))),
      ∃ D : DerivedPicardScalarData J O (@F₀), HEq D.extension E := by
  intro H' h' T' hHT Rgen RD F' chain' hSub1 hSub2 F₀ hH' hH'' hF hZero hT hR hRD Etrunc eFact
  obtain ⟨η, hηEquiv, hηHEq⟩ := scalarDataGenericKey J E hHT hSub1 hSub2 Etrunc
  exact scalarDataBuild J E (chain' := chain') hH' hH'' rfl hF hZero hT hR hRD rfl eFact Etrunc η
    hηEquiv hηHEq (scalarDataGenericNat J E hHT hSub1 hSub2 Etrunc eFact η hηEquiv hηHEq)

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- From scalar extension data, build derived Picard scalar comparison data. -/
@[blueprint "derived_picard_scalar_data_existence"]
theorem derivedPicard_scalarDataExistence :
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
    ∀ (F : PicardStackDiagram.LocalizedMaps H h Q.obj)
      (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
      (hAssign : IsDerivedPicardAssignment J T Q H h (@F) (@chain)),
      ∀ O : Sheaf J RingCat.{w},
        ∀ (hM : Abelian (SheafOfModules.{w} O)),
          letI := hM
          letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
          ∀ (E : ScalarPicardExtensionData
            (letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive;
              goodTruncationArrow (SheafOfModules.{w} O))
            (DerivedCategory.Q (C := SheafOfModules.{w} O))),
            ∃ D : DerivedPicardScalarData J O (@F), HEq D.extension E := by
  intro Q H T h F chain hAssign O hM E
  letI := hM
  letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
  haveI : HasSheafify J AddCommGrpCat.{w} := (abelianSheafification_of_slices J).1
  haveI : J.WEqualsLocallyBijective AddCommGrpCat.{w} :=
    (abelianSheafification_of_slices J).2
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (Sheaf J AddCommGrpCat.{w}) := hA.toPreadditive
  let zM : HasZeroMorphisms (SheafOfModules.{w} O) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
  let zA : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  haveI hZero : @CategoryTheory.Functor.PreservesZeroMorphisms _ _ _ _ zM zA
      (SheafOfModules.toSheaf.{w} O) := inferInstance
  haveI hLim : PreservesFiniteLimits (SheafOfModules.toSheaf.{w} O) := inferInstance
  haveI hColim : PreservesFiniteColimits (SheafOfModules.toSheaf.{w} O) := inferInstance
  haveI : (SheafOfModules.toSheaf.{w} O).Additive :=
    (SheafOfModules.toSheaf.{w} O).additive_of_preserves_binary_products
  obtain ⟨eGood, -⟩ := goodTruncationMapIso (SheafOfModules.toSheaf.{w} O)
  let R : @CochainComplex (SheafOfModules.{w} O) _ zM ℤ _ _ ⥤
      @CochainComplex (Sheaf J AddCommGrpCat.{w}) _ zA ℤ _ _ :=
    (letI : (SheafOfModules.toSheaf.{w} O).PreservesZeroMorphisms := hZero;
     (SheafOfModules.toSheaf.{w} O).mapHomologicalComplex (.up ℤ))
  -- The truncation field reads the target with the zero morphisms of `hA`; the
  -- comparison target below is handled generically (see `key`).
  have L : ∀ z' : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}), zA = z' →
      R ⋙ @goodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ zA _ _ =
      R ⋙ @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ zA z' _ _ := by
    rintro z' rfl
    have hId : transportComplexZero zA zA = 𝟭 _ := rfl
    unfold transportedGoodTruncationArrow
    rw [hId, Functor.id_comp]
  let eZ : ∀ z' : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}),
      @goodTruncationArrow (SheafOfModules.{w} O) _ zM _ _ ⋙
          (SheafOfModules.toSheaf.{w} O).mapArrow ≅
        R ⋙ @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ zA z' _ _ :=
    fun z' => eGood ≪≫ eqToIso (L z' (Subsingleton.elim _ _))
  let eT : @goodTruncationArrow (SheafOfModules.{w} O) _ zM _ _ ⋙
      (SheafOfModules.toSheaf.{w} O).mapArrow ≅ R ⋙ T := eZ _
  exact scalarDataOfAssignment J E (T' := T) (Rgen := R) (chain' := chain) (F₀ := F)
    hAssign.1 hAssign.2.1 hAssign.2.2 rfl HEq.rfl HEq.rfl hZero
    (transportedGoodTruncationArrow_congr _ _ _ _ _ _ _) rfl rfl eT
    (SheafOfModules.toSheaf.{w} O).mapDerivedCategoryFactors

end AbelianSheaves

end HodgeAtoms.Stack
