module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.site_inclusion_fppf
import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import StacksFrontier.AlgebraicGeometry.Spaces.Descent.SpacesOverSpaces.CoproductAlgebraicityAtlas
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductSummand
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductInclusion
import Mathlib.CategoryTheory.Sites.Equivalence
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Subcanonical
import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilies
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_incl_presheaf_etale_general

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack.StacksBridge

namespace HodgeAtoms.Stack

universe u v

private noncomputable def termScheme_isTerminal : IsTerminal Stacks.AlgebraicGeometry.integerBase.{u} :=
  specULiftZIsTerminal

/-- The unique morphism from a presheaf to the functor of points of the terminal scheme. -/
private noncomputable def termSchemeQ (F : SchemePresheaf.{u}) : F ⟶ yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u} where
  app := fun T => TypeCat.ofHom fun (_ : F.obj T) => termScheme_isTerminal.from T.unop
  naturality := by
    intro X Y f
    ext x
    exact IsTerminal.hom_ext termScheme_isTerminal _ _

/-- Any two morphisms to the functor of points of the terminal scheme are equal. -/
private theorem eq_termSchemeQ {F : SchemePresheaf.{u}} (f g : F ⟶ yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}) :
    f = g := by
  ext T x
  exact IsTerminal.hom_ext termScheme_isTerminal _ _

/-- Restriction of a morphism of presheaves over `S` to the big fppf site of `S`. -/
private def restrMap {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F F' : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S} {q' : F' ⟶ yoneda.obj S}
    (f : F ⟶ F') (hf : f ≫ q' = q) :
    (spaceRestriction B S hS F q).toFunctor ⟶ (spaceRestriction B S hS F' q').toFunctor where
  app := fun X => TypeCat.ofHom fun
      (x : (spaceRestriction B S hS F q).toFunctor.obj X) =>
    Subtype.mk (f.app _ x.1) ((mem_spaceRestriction_iff B S hS F' q' X _).2 (by
      have hx := (mem_spaceRestriction_iff B S hS F q X x.1).1 x.2
      have hcomp := congrArg (fun φ => φ.app ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op.obj X) x.1) hf
      simp only [NatTrans.comp_app, types_comp_apply] at hcomp
      exact hcomp.trans hx))
  naturality := by
    intro X Y φ
    ext x
    apply Subtype.ext
    show f.app _ (F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op.map φ) x.1) =
      F'.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op.map φ) (f.app _ x.1)
    exact f.naturality_apply _ x.1

private theorem restrMap_app {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F F' : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S} {q' : F' ⟶ yoneda.obj S}
    (f : F ⟶ F') (hf : f ≫ q' = q) (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
    (x : (spaceRestriction B S hS F q).toFunctor.obj X) :
    ((restrMap f hf).app X x).1 = f.app _ x.1 := rfl

private theorem restrMap_comp {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F F' F'' : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S} {q' : F' ⟶ yoneda.obj S}
    {q'' : F'' ⟶ yoneda.obj S} (f : F ⟶ F') (g : F' ⟶ F'') (hf : f ≫ q' = q)
    (hg : g ≫ q'' = q') (hfg : (f ≫ g) ≫ q'' = q) :
    restrMap (B := B) (hS := hS) f hf ≫ restrMap g hg = restrMap (f ≫ g) hfg := by
  ext X x
  rfl

private theorem restrMap_id {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S} (hq : (𝟙 F) ≫ q = q) :
    restrMap (B := B) (hS := hS) (𝟙 F) hq = 𝟙 (spaceRestriction B S hS F q).toFunctor := by
  ext X x
  rfl

/-- The restriction of an fppf sheaf on all schemes to a big fppf site is a sheaf there. -/
private theorem isSheafSpaceRestrictionTerm (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F : SchemePresheaf.{u}} (qS : F ⟶ yoneda.obj S)
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F) :
    Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)
      (spaceRestriction B S hS F qS).toFunctor := by
  have hcont : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).IsContinuous (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)
      Scheme.fppfTopology.{u} := bigFppfOver_toScheme_isContinuous_fppf B S hS
  have hF' := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op_comp_isSheaf_of_isSheaf
    (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) Scheme.fppfTopology.{u} F hF
  have hY := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op_comp_isSheaf_of_isSheaf
    (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) Scheme.fppfTopology.{u} (yoneda.obj S)
    (Scheme.fppfTopology.{u}.yoneda.obj S).property
  rw [isSheaf_iff_isSheaf_of_type] at hF' hY ⊢
  rw [Subfunctor.isSheaf_iff _ hF']
  intro X s hs
  rw [mem_spaceRestriction_iff]
  refine (hY _ hs).isSeparatedFor.ext (fun Y f hf => ?_)
  have h1 := (mem_spaceRestriction_iff B S hS F qS (op Y) _).1 hf
  have h2 := NatTrans.naturality_apply qS ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f).op s
  have h3 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f ≫ qS.app _ s = B.inclusion.map Y.hom :=
    h2.symm.trans h1
  change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f ≫ qS.app _ s =
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f ≫ B.inclusion.map X.unop.hom
  rw [h3, ← Over.w f]
  rfl

/-- The representable sheaf of `S ⨿ S`, for `S` the terminal scheme, is the binary coproduct
of two copies of the representable sheaf of `S` in fppf sheaves on all schemes. -/
private noncomputable def doubleBase_isColimit :
    IsColimit (BinaryCofan.mk
      (Scheme.fppfTopology.{u}.yoneda.map (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _))
      (Scheme.fppfTopology.{u}.yoneda.map (@coprod.inr Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _))) := by
  classical
  let J := Scheme.fppfTopology.{u}
  let D : Scheme.{u} := Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}
  let c : Cofan (fun _ : WalkingPair => Stacks.AlgebraicGeometry.integerBase.{u}) :=
    Cofan.mk D (fun i => i.casesOn (coprod.inl : Stacks.AlgebraicGeometry.integerBase.{u} ⟶ D) (coprod.inr : Stacks.AlgebraicGeometry.integerBase.{u} ⟶ D))
  have hcover : Sieve.ofArrows _ c.inj ∈ J D := by
    have hz : Presieve.ofArrows _ c.inj ∈ Scheme.zariskiPrecoverage D := by
      rw [Scheme.ofArrows_mem_precoverage_iff
        (@IsOpenImmersion.{u} : MorphismProperty Scheme.{u})]
      refine ⟨fun x => ?_, fun i => ?_⟩
      · obtain ⟨y | y, rfl⟩ := (coprodMk Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u}).surjective x
        · exact ⟨WalkingPair.left, y, by
            show (coprod.inl : Stacks.AlgebraicGeometry.integerBase.{u} ⟶ D) y = coprodMk Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} (.inl y)
            rw [coprodMk_inl]⟩
        · exact ⟨WalkingPair.right, y, by
            show (coprod.inr : Stacks.AlgebraicGeometry.integerBase.{u} ⟶ D) y = coprodMk Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} (.inr y)
            rw [coprodMk_inr]⟩
      · cases i
        · exact inferInstanceAs (IsOpenImmersion (coprod.inl : Stacks.AlgebraicGeometry.integerBase.{u} ⟶ D))
        · exact inferInstanceAs (IsOpenImmersion (coprod.inr : Stacks.AlgebraicGeometry.integerBase.{u} ⟶ D))
    have hf := Scheme.zariskiPrecoverage_le_fppfPrecoverage D hz
    exact Precoverage.generate_mem_toGrothendieck hf
  have hempty : ∀ (Y : Scheme.{u}), IsInitial Y → (⊥ : Sieve Y) ∈ J Y := by
    intro Y hY
    have h0 : (⊥ : Sieve (∅ : Scheme.{u})) ∈ J ∅ := Scheme.bot_mem_grothendieckTopology ∅
    let e : Y ≅ (∅ : Scheme.{u}) := hY.uniqueUpToIso AlgebraicGeometry.emptyIsInitial
    haveI : IsIso e.hom := ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩
    have h1 := (J.pullback_mem_iff_of_isIso (i := e.hom)
      (S := (⊥ : Sieve (∅ : Scheme.{u})))).2 h0
    simpa using h1
  have hdisj : ∀ {i j : WalkingPair}, i ≠ j → ∀ {Y : Scheme.{u}} (a : Y ⟶ Stacks.AlgebraicGeometry.integerBase.{u})
      (b : Y ⟶ Stacks.AlgebraicGeometry.integerBase.{u}), a ≫ c.inj i = b ≫ c.inj j → Nonempty (IsInitial Y) := by
    intro i j hij Y a b hab
    have hcoc : IsColimit (BinaryCofan.mk
        (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _)
        (@coprod.inr Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _)) := by
      refine BinaryCofan.isColimitMk (fun s => coprod.desc s.inl s.inr)
        (fun s => coprod.inl_desc _ _) (fun s => coprod.inr_desc _ _) ?_
      intro s m hm1 hm2
      apply coprod.hom_ext
      · rw [coprod.inl_desc]
        exact hm1
      · rw [coprod.inr_desc]
        exact hm2
    have hpbinit : IsPullback (initial.to _) (initial.to _)
        (coprod.inl : Stacks.AlgebraicGeometry.integerBase.{u} ⟶ D) (coprod.inr : Stacks.AlgebraicGeometry.integerBase.{u} ⟶ D) :=
      FinitaryExtensive.isPullback_initial_to hcoc
        ⟨WalkingPair.left⟩ ⟨WalkingPair.right⟩ (by decide)
    have hP : IsInitial (pullback (coprod.inl : Stacks.AlgebraicGeometry.integerBase.{u} ⟶ D) (coprod.inr : Stacks.AlgebraicGeometry.integerBase.{u} ⟶ D)) :=
      IsInitial.ofIso initialIsInitial hpbinit.isoPullback
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact ⟨IsInitial.ofStrict (pullback.lift a b hab) hP⟩
    · exact ⟨IsInitial.ofStrict (pullback.lift b a hab.symm) hP⟩
    · exact (hij rfl).elim
  haveI : ∀ i, Mono (c.inj i) := fun i => i.casesOn
    (inferInstanceAs (Mono (coprod.inl : Stacks.AlgebraicGeometry.integerBase.{u} ⟶ D)))
    (inferInstanceAs (Mono (coprod.inr : Stacks.AlgebraicGeometry.integerBase.{u} ⟶ D)))
  have hc := J.isColimitCofanMkYoneda (fun _ : WalkingPair => Stacks.AlgebraicGeometry.integerBase.{u}) (c := c)
    hcover hempty hdisj
  refine BinaryCofan.isColimitMk
    (fun s => hc.desc (Cofan.mk s.pt fun i => i.casesOn s.inl s.inr)) ?_ ?_ ?_
  · exact fun s => Cofan.IsColimit.fac hc _ WalkingPair.left
  · exact fun s => Cofan.IsColimit.fac hc _ WalkingPair.right
  intro s m hmL hmR
  refine Cofan.IsColimit.hom_ext hc m
    (hc.desc (Cofan.mk s.pt fun i => i.casesOn s.inl s.inr)) ?_
  rintro (_ | _)
  · calc Scheme.fppfTopology.{u}.yoneda.map (c.inj WalkingPair.left) ≫ m = s.inl := hmL
      _ = Scheme.fppfTopology.{u}.yoneda.map (c.inj WalkingPair.left) ≫
          hc.desc (Cofan.mk s.pt fun i => i.casesOn s.inl s.inr) := by
          symm
          exact Cofan.IsColimit.fac hc _ _
  · calc Scheme.fppfTopology.{u}.yoneda.map (c.inj WalkingPair.right) ≫ m = s.inr := hmR
      _ = Scheme.fppfTopology.{u}.yoneda.map (c.inj WalkingPair.right) ≫
          hc.desc (Cofan.mk s.pt fun i => i.casesOn s.inl s.inr) := by
          symm
          exact Cofan.IsColimit.fac hc _ _

/-- A summand inclusion into a coproduct of algebraic spaces is representable by étale
morphisms of schemes: after base change along any morphism from a scheme, it is given by an
étale morphism of schemes. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.coproduct_incl_presheaf_etale"]
theorem coproductIncl_presheaf_etale {I : Type} [Small.{u} I] {Z : I → AlgSpace.{u}}
    {W : AlgSpace.{u}} (ι : ∀ i, Z i ⟶ W) (hι : IsColimit (Cofan.mk W ι)) (i : I) :
    MorphismProperty.presheaf @Etale (ι i).hom :=
  coproductIncl_presheaf_etale_general ι hι i

end HodgeAtoms.Stack
