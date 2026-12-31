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

/-- The chain square of additive morphisms, on abstract Picard stack diagrams: from
`m ≅ c`, a square `c ≫ cL ≅ cK ≫ g₁`, a square `g₁ ≫ aL ≅ aK ≫ g₂` and `Fm ≅ g₂`,
the composite `m ≫ (cL ≫ aL)` is isomorphic to `(cK ≫ aK) ≫ Fm`. -/
private theorem isIsomorphic_chainSquare_of_parts {B : Type*} [Category* B]
    {A A' X X' Y Y' : PicardStackDiagram B} {hA : A.Transition} {hA' : A'.Transition}
    {hX : X.Transition} {hX' : X'.Transition} {hY : Y.Transition} {hY' : Y'.Transition}
    {m c : A.Hom A' hA hA'} {cK : A.Hom X hA hX} {cL : A'.Hom X' hA' hX'}
    {g₁ : X.Hom X' hX hX'} {aK : X.Hom Y hX hY} {aL : X'.Hom Y' hX' hY'}
    {g₂ Fm : Y.Hom Y' hY hY'}
    (h1 : m.IsIsomorphic c) (hsq : (c.comp cL).IsIsomorphic (cK.comp g₁))
    (hsquare : (g₁.comp aL).IsIsomorphic (aK.comp g₂)) (hb : Fm.IsIsomorphic g₂) :
    (m.comp (cL.comp aL)).IsIsomorphic ((cK.comp aK).comp Fm) := by
  open PicardStackMorphism in
  exact (IsIsomorphic.comp h1 (IsIsomorphic.refl _)).trans <|
    (comp_assoc_isIsomorphic c cL aL).symm.trans <|
    (IsIsomorphic.comp hsq (IsIsomorphic.refl aL)).trans <|
    (comp_assoc_isIsomorphic cK g₁ aL).trans <|
    (IsIsomorphic.comp (IsIsomorphic.refl cK) hsquare).trans <|
    (comp_assoc_isIsomorphic cK aK g₂).symm.trans <|
    IsIsomorphic.comp (IsIsomorphic.refl _) hb.symm

/-- Naturality of the generic scalar comparison: the comparison built from the
scalar extension presentation and the truncation pushforward is a natural
restriction, by the chain square on arrows and roofs on derived morphisms. -/
theorem scalarDataGenericNat
    (E : ScalarPicardExtensionData Tmod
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
      (Etrunc : Tmod ⋙ (SheafOfModules.toSheaf.{w} O).mapArrow ≅ Rgen ⋙ T')
      (eFact : (DerivedCategory.Q (C := SheafOfModules.{w} O)) ⋙ RD ≅
        Rgen ⋙ (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})))
      (η : ∀ K, ((E.diagram K).reindex
            (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
          (H' (Rgen.obj K))
          (PicardStackDiagram.reindexTransition
            (multiplicativeScalarRestrictionSection O.obj).toFunctor
            (E.transition K)) (h' (Rgen.obj K)))
      (hEquiv : ∀ K, PicardStackDiagram.IsEquivalence (η K))
      (hηHEq : ∀ K, HEq (η K) ((E.comparison K).comp
        (additiveQuotientPushforward J (Etrunc.app K).hom))),
      PicardStackDiagram.IsNaturalRestriction
        (multiplicativeScalarRestrictionSection O.obj).toFunctor Rgen RD
        (Q := DerivedCategory.Q (C := SheafOfModules.{w} O))
        (Q' := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) eFact
        (H := E.diagram) (H' := H') (h := E.transition) (h' := h')
        E.map F' η := by
  intro H' h' T' hHT
  have hH : H' = fun K => PicardStackDiagram.ofArrow J (T'.obj K) :=
    funext fun K => congrArg Sigma.fst (hHT K)
  subst hH
  have hh : ∀ K, h' K = quotientPicardRestriction J (T'.obj K) :=
    fun K => eq_of_heq (Sigma.ext_iff.mp (hHT K)).2
  have hhfun : h' = fun K => quotientPicardRestriction J (T'.obj K) :=
    funext hh
  subst hhfun
  intro Rgen RD F' chain' hSub1 hSub2 Etrunc eFact η hEquiv hηHEq
  refine PicardStackDiagram.isNaturalRestriction_of_roofs
    (multiplicativeScalarRestrictionSection O.obj).toFunctor Rgen RD eFact
    _ _ E.chain chain' E.roofs hSub2 η hEquiv ?_ ?_
  · intro K L f
    have eK : η K = (E.comparison K).comp
        (additiveQuotientPushforward J (Etrunc.app K).hom) :=
      eq_of_heq (hηHEq K)
    have eL : η L = (E.comparison L).comp
        (additiveQuotientPushforward J (Etrunc.app L).hom) :=
      eq_of_heq (hηHEq L)
    rw [eK, eL]
    -- `g₁` and `g₂` keep the types given by `E.chain_quotient` and `hSub1`; restating
    -- them by hand makes every composite with them slow to elaborate.
    obtain ⟨g₁, hg₁, hsq⟩ := E.chain_quotient f
    obtain ⟨g₂, hg₂, hheq⟩ := hSub1 (Rgen.map f)
    have hb : (@F' _ _ ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).map
        (Rgen.map f))).IsIsomorphic g₂ := by
      have heq : chain' (Rgen.map f) = g₂ := eq_of_heq hheq
      rw [← heq]
      exact hSub2.1 (Rgen.map f)
    have hsquare := @additiveQuotientPushforward_iso_square _ _ J _ _
      ((SheafOfModules.toSheaf O).mapArrow.obj (Tmod.obj K))
      ((SheafOfModules.toSheaf O).mapArrow.obj (Tmod.obj L))
      (T'.obj (Rgen.obj K)) (T'.obj (Rgen.obj L))
      ((SheafOfModules.toSheaf O).mapArrow.map (Tmod.map f))
      (T'.map (Rgen.map f))
      (Etrunc.app K) (Etrunc.app L)
      (Etrunc.hom.naturality f) g₁ g₂ hg₁ hg₂
    have key := @isIsomorphic_chainSquare_of_parts _ _
      ((E.diagram K).reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor)
      ((E.diagram L).reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor)
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj (Tmod.obj K)))
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj (Tmod.obj L)))
      (PicardStackDiagram.ofArrow J (T'.obj (Rgen.obj K)))
      (PicardStackDiagram.ofArrow J (T'.obj (Rgen.obj L)))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor (E.transition K))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor (E.transition L))
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj (Tmod.obj K)))
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj (Tmod.obj L)))
      (quotientPicardRestriction J (T'.obj (Rgen.obj K)))
      (quotientPicardRestriction J (T'.obj (Rgen.obj L)))
      ((E.map ((DerivedCategory.Q (C := SheafOfModules.{w} O)).map f)).reindex
        (multiplicativeScalarRestrictionSection O.obj).toFunctor)
      ((E.chain f).reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor)
      (E.comparison K) (E.comparison L) g₁
      (@additiveQuotientPushforward _ _ J _ _
        ((SheafOfModules.toSheaf O).mapArrow.obj (Tmod.obj K)) (T'.obj (Rgen.obj K))
        (Etrunc.app K).hom)
      (@additiveQuotientPushforward _ _ J _ _
        ((SheafOfModules.toSheaf O).mapArrow.obj (Tmod.obj L)) (T'.obj (Rgen.obj L))
        (Etrunc.app L).hom)
      g₂ (F' ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).map (Rgen.map f)))
      ((E.roofs.1 f).reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor) hsq
      hsquare hb
    convert key using 6
  · intro K L f
    obtain ⟨X', s, hs, g, rfl⟩ := DerivedCategory.right_fac f
    exact ⟨X', s, g, hs, by
      haveI := hs
      rw [← Category.assoc, IsIso.hom_inv_id, CategoryTheory.Category.id_comp]⟩


end GenericChain

end HodgeAtoms.Stack
