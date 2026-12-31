module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilies
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_ess_surj
import StacksFrontier.AlgebraicGeometry.Spaces.Descent.SpacesOverSpaces.CoproductAlgebraicityAtlas
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.StacksBridge

universe u v

/-- Restriction of a coproduct of algebraic spaces to a big fppf site over the terminal scheme
containing the terminal scheme, the atlas domains of chosen étale presentations of the summands
and of the whole space, and the scheme-theoretic disjoint union of the summand atlas domains is
a coproduct in sheaves of sets on that site. -/
@[blueprint "site_cofan_is_colimit"]
noncomputable def siteCofan_isColimit {I : Type v} [Small.{u} I]
    {Z : I → AlgSpace.{u}} {W : AlgSpace.{u}} (ι : ∀ i, Z i ⟶ W)
    (hι : IsColimit (Cofan.mk W ι)) (πZ : ∀ j, EtalePresentation (Z j).obj)
    (πW : EtalePresentation W.obj) {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} (hS0 : B.Contains Stacks.AlgebraicGeometry.integerBase.{u})
    (hπZ : ∀ j, B.Contains (πZ j).U) (hπW : B.Contains πW.U)
    (hsigma : B.Contains (∐ fun j => (πZ j).U))
    (qZ : ∀ j, (Z j).obj ⟶ yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u})
    (qW : W.obj ⟶ yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}) :
    IsColimit (Cofan.mk
      (⟨(spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 W.obj qW).toFunctor,
        (isAlgebraicSpace_spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 W.obj W.property qW πW hπW).isSheaf⟩ :
        Sheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase.{u} hS0) (Type u))
      (fun j => (ObjectProperty.homMk
        (spaceRestrictionMap (ι j).hom (by ext T x; exact specULiftZIsTerminal.hom_ext _ _)) :
        (⟨(spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (Z j).obj (qZ j)).toFunctor,
          (isAlgebraicSpace_spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (Z j).obj (Z j).property
            (qZ j) (πZ j) (hπZ j)).isSheaf⟩ :
          Sheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase.{u} hS0) (Type u)) ⟶
          ⟨(spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 W.obj qW).toFunctor,
            (isAlgebraicSpace_spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 W.obj W.property
              qW πW hπW).isSheaf⟩))) := by
  classical
  have eqTerm : ∀ {F : SchemePresheaf.{u}} (f g : F ⟶ yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}), f = g := by
    intro F f g
    ext T x
    exact specULiftZIsTerminal.hom_ext _ _
  have hX : ∀ j, Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase.{u} hS0
      (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (Z j).obj (qZ j)).toFunctor :=
    fun j => isAlgebraicSpace_spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 _ (Z j).property _ (πZ j) (hπZ j)
  have hWB : Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase.{u} hS0
      (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 W.obj qW).toFunctor :=
    isAlgebraicSpace_spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 _ W.property _ πW hπW
  have hcharts := fun j => exists_chart_spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (Z j).obj
    (qZ j) (πZ j) (hπZ j)
  choose V x e _hstr key using hcharts
  haveI : MorphismProperty.RespectsIso (@Surjective.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  haveI : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hsurj : ∀ j, MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0))
      (yonedaEquiv.symm (x j)) := fun j => key j _ (πZ j).isEtaleAtlas.surjective
  have het : ∀ j, MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0))
      (yonedaEquiv.symm (x j)) := fun j => key j _ (πZ j).isEtaleAtlas.etale
  have hsum : B.Contains (∐ fun j => (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj (V j)) := by
    have eσ : (∐ fun j => (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj (V j)) ≅ (∐ fun j => (πZ j).U) :=
      { hom := Limits.Sigma.desc fun j => (e j).hom ≫ Sigma.ι (fun j => (πZ j).U) j
        inv := Limits.Sigma.desc fun j => (e j).inv ≫
          Sigma.ι (fun j => (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj (V j)) j
        hom_inv_id := by
          apply Sigma.hom_ext
          intro j
          simp
        inv_hom_id := by
          apply Sigma.hom_ext
          intro j
          simp }
    show (Stacks.AlgebraicGeometry.Scheme.size (∐ fun j => (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj (V j))) < B.cutoff
    rw [Stacks.AlgebraicGeometry.Scheme.size_congr eσ]
    exact hsigma
  let Y := Stacks.AlgebraicGeometry.Space.Descent.algebraicSheafCoproductOfContainsSigma
    (fun j => (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (Z j).obj (qZ j)).toFunctor) hX V
    (fun j => yonedaEquiv.symm (x j)) hsurj het hsum
  let WBsheaf : Sheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase.{u} hS0) (Type u) :=
    ⟨(spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 W.obj qW).toFunctor, hWB.isSheaf⟩
  let α : Y.sheaf.obj ⟶ (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 W.obj qW).toFunctor :=
    Y.desc WBsheaf (fun j => spaceRestrictionMap (ι j).hom (eqTerm _ _))
  have hα : ∀ j, (Y.ι j).hom ≫ α = spaceRestrictionMap (ι j).hom (eqTerm _ _) :=
    fun j => Y.ι_desc _ _ j
  choose F0 hF0alg qF0 πF0 hF0 using
    exists_spaceRestriction_iso B Stacks.AlgebraicGeometry.integerBase.{u} hS0 Y.sheaf.obj Y.isAlgebraicSpace
  have hπF0 : B.Contains πF0.U := hF0.1
  let eF : (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 F0 qF0).toFunctor ≅ Y.sheaf.obj :=
    Classical.choice hF0.2
  have hlegF : ∀ j, ∃! ℓ : (Z j).obj ⟶ F0, ℓ ≫ qF0 = qZ j ∧
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase.{u} hS0)ᵒᵖ)
        (y : (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (Z j).obj (qZ j)).toFunctor.obj X),
        (((Y.ι j).hom ≫ eF.inv).app X y).1 = ℓ.app _ y.1 :=
    fun j => existsUnique_hom_of_spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (Z j).property.isSheaf
      hF0alg.isSheaf _ qF0 (πZ j) (hπZ j) ((Y.ι j).hom ≫ eF.inv)
  choose ℓ hℓ using fun j => (hlegF j).exists
  have hrestrℓ : ∀ j, spaceRestrictionMap (ℓ j) (hℓ j).1 = (Y.ι j).hom ≫ eF.inv := by
    intro j
    ext X y
    apply Subtype.ext
    exact (spaceRestrictionMap_app _ _ X y).trans ((hℓ j).2 X y).symm
  let Fhat : AlgSpace.{u} := ⟨F0, hF0alg⟩
  let mAlg : W ⟶ Fhat := hι.desc (Cofan.mk Fhat (fun j => ObjectProperty.homMk (ℓ j)))
  have hmfac : ∀ j, (ι j).hom ≫ mAlg.hom = ℓ j := by
    intro j
    have h := hι.fac (Cofan.mk Fhat (fun j => ObjectProperty.homMk (ℓ j))) ⟨j⟩
    have h2 := congrArg (fun φ : Z j ⟶ Fhat => φ.hom) h
    exact h2
  let β : (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 W.obj qW).toFunctor ⟶ Y.sheaf.obj :=
    spaceRestrictionMap mAlg.hom (eqTerm _ _) ≫ eF.hom
  have hβleg : ∀ j, spaceRestrictionMap (ι j).hom (eqTerm _ _) ≫ β = (Y.ι j).hom := by
    intro j
    have hcomp : spaceRestrictionMap (B := B) (hS := hS0) (ι j).hom
        (eqTerm ((ι j).hom ≫ qW) (qZ j)) ≫
        spaceRestrictionMap mAlg.hom (eqTerm (mAlg.hom ≫ qF0) qW) =
        spaceRestrictionMap ((ι j).hom ≫ mAlg.hom)
          (eqTerm (((ι j).hom ≫ mAlg.hom) ≫ qF0) (qZ j)) :=
      spaceRestrictionMap_comp _ _ _ _ _
    show spaceRestrictionMap (ι j).hom _ ≫ (spaceRestrictionMap mAlg.hom _ ≫ eF.hom) = _
    rw [← Category.assoc, hcomp, hmfac j, hrestrℓ j, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hαβ : α ≫ β = 𝟙 Y.sheaf.obj := by
    apply Y.desc_ext
    intro j
    rw [← Category.assoc, hα j, hβleg j]
    simp
  have hexn : ∃ n : F0 ⟶ W.obj, n ≫ qW = qF0 ∧
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase.{u} hS0)ᵒᵖ)
        (y : (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 F0 qF0).toFunctor.obj X),
        ((eF.hom ≫ α).app X y).1 = n.app _ y.1 :=
    (existsUnique_hom_of_spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0
      hF0alg.isSheaf W.property.isSheaf qF0 qW πF0 hπF0 (eF.hom ≫ α)).exists
  choose n hnq hagn using hexn
  have hrestrn : spaceRestrictionMap n hnq = eF.hom ≫ α := by
    ext X y
    apply Subtype.ext
    exact (spaceRestrictionMap_app _ _ X y).trans (hagn X y).symm
  have hℓn : ∀ j, ℓ j ≫ n = (ι j).hom := by
    intro j
    have huniq := existsUnique_hom_of_spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (Z j).property.isSheaf
      W.property.isSheaf (qZ j) qW (πZ j) (hπZ j)
      (spaceRestrictionMap (ι j).hom (eqTerm _ _))
    refine huniq.unique ⟨eqTerm _ _, ?_⟩
      ⟨eqTerm _ _, fun X y => spaceRestrictionMap_app _ _ X y⟩
    intro X y
    have hmap : spaceRestrictionMap (B := B) (hS := hS0) (ℓ j) (hℓ j).1 ≫ spaceRestrictionMap n hnq =
        spaceRestrictionMap (ι j).hom
          (eqTerm ((ι j).hom ≫ qW) (qZ j)) := by
      have h2 : ((Y.ι j).hom ≫ eF.inv) ≫ (eF.hom ≫ α) = (Y.ι j).hom ≫ α := by
        simp [Category.assoc]
      rw [hrestrℓ j, hrestrn, h2]
      exact hα j
    have hcomp := congrArg (fun φ => ((φ.app X y).1)) hmap
    simp only [NatTrans.comp_app, types_comp_apply, spaceRestrictionMap_app] at hcomp
    rw [spaceRestrictionMap_app]
    exact hcomp.symm
  have hmn : mAlg.hom ≫ n = 𝟙 W.obj := by
    have hAlg : (ObjectProperty.homMk (mAlg.hom ≫ n) : W ⟶ W) = 𝟙 W := by
      apply hι.hom_ext
      intro j
      apply ObjectProperty.hom_ext
      show (ι j.as).hom ≫ (mAlg.hom ≫ n) = (ι j.as).hom
      rw [← Category.assoc, hmfac j.as, hℓn j.as]
    have h2 := congrArg (fun φ : W ⟶ W => φ.hom) hAlg
    exact h2
  have hβα : β ≫ α = 𝟙 _ := by
    have hcomp : spaceRestrictionMap (B := B) (hS := hS0) mAlg.hom
        (eqTerm (mAlg.hom ≫ qF0) qW) ≫ spaceRestrictionMap n hnq =
        spaceRestrictionMap (mAlg.hom ≫ n)
          (eqTerm ((mAlg.hom ≫ n) ≫ qW) qW) :=
      spaceRestrictionMap_comp _ _ _ _ _
    show (spaceRestrictionMap mAlg.hom _ ≫ eF.hom) ≫ α = 𝟙 _
    rw [Category.assoc, ← hrestrn, hcomp, hmn]
    exact spaceRestrictionMap_id _
  exact Y.isColimit.ofIsoColimit
    (Cocone.ext
      { hom := ObjectProperty.homMk α
        inv := ObjectProperty.homMk β
        hom_inv_id := Sheaf.hom_ext hαβ
        inv_hom_id := Sheaf.hom_ext hβα }
      (fun j => Sheaf.hom_ext (hα j.as)))

end HodgeAtoms.Stack.StacksBridge
