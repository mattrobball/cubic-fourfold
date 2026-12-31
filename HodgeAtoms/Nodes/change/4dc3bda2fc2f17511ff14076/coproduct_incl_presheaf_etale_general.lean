module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.site_cofan_is_colimit
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.site_inclusion_fppf
import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductSummand
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductInclusion
import Mathlib.CategoryTheory.Sites.Equivalence
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Subcanonical
import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilies

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack.StacksBridge

namespace HodgeAtoms.Stack

universe u v

private noncomputable def termScheme_isTerminal : IsTerminal (Stacks.AlgebraicGeometry.integerBase.{u}) :=
  specULiftZIsTerminal

/-- The unique morphism from a presheaf to the functor of points of the terminal scheme. -/
private noncomputable def termSchemeQ (F : SchemePresheaf.{u}) : F ⟶ yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u} :=
  (specULiftZIsTerminal.isTerminalObj yoneda).from F

/-- Any two morphisms to the functor of points of the terminal scheme are equal. -/
private theorem eq_termSchemeQ {F : SchemePresheaf.{u}} (f g : F ⟶ yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}) :
    f = g := by
  ext T x
  exact IsTerminal.hom_ext termScheme_isTerminal _ _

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

/-- A coproduct of algebraic spaces in the category of all algebraic spaces is also a
coproduct in fppf sheaves on all schemes. -/
private noncomputable def sheafCofan_isColimit_of_algSpace {I : Type v} [Small.{u} I]
    {Z : I → AlgSpace.{u}} {W : AlgSpace.{u}} (ι : ∀ i, Z i ⟶ W)
    (hι : IsColimit (Cofan.mk W ι)) :
    IsColimit (Cofan.mk
      (⟨W.obj, W.property.isSheaf⟩ : Sheaf Scheme.fppfTopology.{u} (Type u))
      (fun j => (ObjectProperty.homMk (ι j).hom :
        (⟨(Z j).obj, (Z j).property.isSheaf⟩ : Sheaf Scheme.fppfTopology.{u} (Type u)) ⟶
          ⟨W.obj, W.property.isSheaf⟩))) := by
  classical
  have hexZ : ∀ j, ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ (Z j).obj), EtaleAtlas a :=
    fun j => (Z j).property.exists_etaleAtlas
  choose UZ aZ haZ using hexZ
  let πZ : ∀ j, EtalePresentation (Z j).obj := fun j => ⟨UZ j, aZ j, haZ j⟩
  have hexW : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ W.obj), EtaleAtlas a :=
    W.property.exists_etaleAtlas
  choose UW aW haW using hexW
  let πW : EtalePresentation W.obj := ⟨UW, aW, haW⟩
  let Sfun : Option (Option (Option I)) → Scheme.{u} := fun s =>
    s.elim Stacks.AlgebraicGeometry.integerBase.{u} (fun s' => s'.elim πW.U (fun s'' =>
      s''.elim (∐ UZ) (fun j => (πZ j).U)))
  haveI : Small.{u} (Option I) :=
    ⟨Option (Shrink (I)), ⟨Equiv.optionCongr (equivShrink (I))⟩⟩
  haveI : Small.{u} (Option (Option I)) :=
    ⟨Option (Shrink (Option I)), ⟨Equiv.optionCongr (equivShrink (Option I))⟩⟩
  haveI : Small.{u} (Option (Option (Option I))) :=
    ⟨Option (Shrink (Option (Option I))), ⟨Equiv.optionCongr (equivShrink (Option (Option I)))⟩⟩
  haveI : Small.{u} (Set.range Sfun) :=
    small_of_surjective (f := Set.rangeFactorization Sfun) (by
      rintro ⟨x, ⟨j, rfl⟩⟩
      exact ⟨j, rfl⟩)
  choose B hB using Stacks.AlgebraicGeometry.BigFppfSite.exists_containing (Set.range Sfun)
  have hS0 : B.Contains Stacks.AlgebraicGeometry.integerBase.{u} := hB _ ⟨none, rfl⟩
  have hπW : B.Contains πW.U := hB _ ⟨some none, rfl⟩
  have hπZ : ∀ j, B.Contains (πZ j).U := fun j => hB _ ⟨some (some (some j)), rfl⟩
  have hsigma : B.Contains (∐ UZ) := hB _ ⟨some (some none), rfl⟩
  have hsite := siteCofan_isColimit ι hι πZ πW hS0 hπZ hπW hsigma
    (fun j => termSchemeQ (Z j).obj) (termSchemeQ W.obj)
  have hdesc : ∀ (X : Sheaf Scheme.fppfTopology.{u} (Type u))
      (f : ∀ j, (Z j).obj ⟶ X.obj),
      ∃ m : W.obj ⟶ X.obj, (∀ j, (ι j).hom ≫ m = f j) ∧
        ∀ m' : W.obj ⟶ X.obj, (∀ j, (ι j).hom ≫ m' = f j) → m' = m := by
    intro X f
    let Xsheaf : Sheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase.{u} hS0) (Type u) :=
      ⟨(spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 X.obj (termSchemeQ _)).toFunctor,
        isSheafSpaceRestrictionTerm B Stacks.AlgebraicGeometry.integerBase.{u} hS0 _ X.property⟩
    let siteMap := hsite.desc (Cofan.mk Xsheaf (fun j => ObjectProperty.homMk (spaceRestrictionMap (f j) (eq_termSchemeQ _ _))))
    obtain ⟨mpres, -, hagm⟩ := (existsUnique_hom_of_spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0
      W.property.isSheaf X.property (termSchemeQ W.obj) (termSchemeQ X.obj) πW hπW siteMap.hom).exists
    have hrestrm : spaceRestrictionMap mpres (eq_termSchemeQ _ _) = siteMap.hom := by
      ext T y
      apply Subtype.ext
      exact (spaceRestrictionMap_app _ _ T y).trans (hagm T y).symm
    refine ⟨mpres, fun j => ?_, fun m' hm' => ?_⟩
    · have huniq := existsUnique_hom_of_spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (Z j).property.isSheaf
        X.property (termSchemeQ (Z j).obj) (termSchemeQ X.obj) (πZ j) (hπZ j)
        (spaceRestrictionMap (f j) (eq_termSchemeQ _ _))
      refine huniq.unique ⟨eq_termSchemeQ _ _, ?_⟩
        ⟨eq_termSchemeQ _ _, fun T y => spaceRestrictionMap_app _ _ T y⟩
      intro T y
      have hcompmap : spaceRestrictionMap (B := B) (hS := hS0) (ι j).hom
          (eq_termSchemeQ ((ι j).hom ≫ termSchemeQ W.obj) (termSchemeQ (Z j).obj)) ≫
          spaceRestrictionMap mpres (eq_termSchemeQ (mpres ≫ termSchemeQ X.obj) (termSchemeQ W.obj)) =
          spaceRestrictionMap ((ι j).hom ≫ mpres)
            (eq_termSchemeQ (((ι j).hom ≫ mpres) ≫ termSchemeQ X.obj) (termSchemeQ (Z j).obj)) :=
        spaceRestrictionMap_comp _ _ _ _ _
      have hfac : spaceRestrictionMap (ι j).hom
          (eq_termSchemeQ ((ι j).hom ≫ termSchemeQ W.obj) (termSchemeQ (Z j).obj)) ≫ siteMap.hom =
          spaceRestrictionMap (f j) (eq_termSchemeQ ((f j) ≫ termSchemeQ X.obj) (termSchemeQ (Z j).obj)) :=
        congrArg (fun φ => φ.hom) (hsite.fac (Cofan.mk Xsheaf (fun j => ObjectProperty.homMk (spaceRestrictionMap (f j) (eq_termSchemeQ _ _)))) ⟨j⟩)
      have hcomp2 : spaceRestrictionMap (B := B) (hS := hS0) ((ι j).hom ≫ mpres)
          (eq_termSchemeQ (((ι j).hom ≫ mpres) ≫ termSchemeQ X.obj) (termSchemeQ (Z j).obj)) =
          spaceRestrictionMap (f j) (eq_termSchemeQ ((f j) ≫ termSchemeQ X.obj) (termSchemeQ (Z j).obj)) := by
        rw [← hcompmap, hrestrm]
        exact hfac
      have hcomp := congrArg (fun φ => ((φ.app T y).1)) hcomp2
      rw [spaceRestrictionMap_app, spaceRestrictionMap_app] at hcomp
      rw [spaceRestrictionMap_app]
      exact hcomp.symm
    · have huniq := existsUnique_hom_of_spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0
        W.property.isSheaf X.property (termSchemeQ W.obj) (termSchemeQ X.obj) πW hπW siteMap.hom
      refine huniq.unique ⟨eq_termSchemeQ _ _, ?_⟩ ⟨eq_termSchemeQ _ _, hagm⟩
      intro T y
      have hrestrm'sheaf : ObjectProperty.homMk (spaceRestrictionMap m' (eq_termSchemeQ _ _)) = siteMap := by
        apply hsite.hom_ext
        intro j
        apply Sheaf.hom_ext
        calc spaceRestrictionMap (ι j.as).hom
              (eq_termSchemeQ ((ι j.as).hom ≫ termSchemeQ W.obj) (termSchemeQ (Z j.as).obj)) ≫
              spaceRestrictionMap m' (eq_termSchemeQ (m' ≫ termSchemeQ X.obj) (termSchemeQ W.obj))
            = spaceRestrictionMap ((ι j.as).hom ≫ m')
                (eq_termSchemeQ (((ι j.as).hom ≫ m') ≫ termSchemeQ X.obj) (termSchemeQ (Z j.as).obj)) :=
              spaceRestrictionMap_comp _ _ _ _ _
          _ = spaceRestrictionMap (f j.as) (eq_termSchemeQ ((f j.as) ≫ termSchemeQ X.obj) (termSchemeQ (Z j.as).obj)) := by
              rw [hm' j.as]
          _ = spaceRestrictionMap (ι j.as).hom
                (eq_termSchemeQ ((ι j.as).hom ≫ termSchemeQ W.obj) (termSchemeQ (Z j.as).obj)) ≫
                siteMap.hom :=
              (congrArg (fun φ => φ.hom) (hsite.fac (Cofan.mk Xsheaf (fun j => ObjectProperty.homMk (spaceRestrictionMap (f j) (eq_termSchemeQ _ _)))) j)).symm
      have hrestrm' : spaceRestrictionMap m' (eq_termSchemeQ _ _) = siteMap.hom :=
        congrArg (fun φ => φ.hom) hrestrm'sheaf
      have hcomp := congrArg (fun φ => ((φ.app T y).1)) hrestrm'
      rw [spaceRestrictionMap_app] at hcomp
      exact hcomp.symm
  choose descObj hdescObj using hdesc
  refine Cofan.IsColimit.mk (Cofan.mk _
      (fun j => (ObjectProperty.homMk (ι j).hom :
        (⟨(Z j).obj, (Z j).property.isSheaf⟩ : Sheaf Scheme.fppfTopology.{u} (Type u)) ⟶
          ⟨W.obj, W.property.isSheaf⟩)))
    (fun s => ObjectProperty.homMk (descObj s.pt (fun j => (s.inj j).hom))) ?_ ?_
  · intro s j
    apply Sheaf.hom_ext
    show (ι j).hom ≫ descObj s.pt (fun j => (s.inj j).hom) = (s.inj j).hom
    exact (hdescObj s.pt _).1 j
  · intro s m hm
    apply Sheaf.hom_ext
    show m.hom = descObj s.pt (fun j => (s.inj j).hom)
    exact (hdescObj s.pt _).2 m.hom (fun j => congrArg (fun φ => φ.hom) (hm j))

/-- A summand inclusion into a coproduct of algebraic spaces, for a family indexed by a
`u`-small type in any universe, is representable by étale morphisms of schemes: after base
change along any morphism from a scheme, it is given by an étale morphism of schemes. -/
@[blueprint "coproduct_incl_presheaf_etale_general"]
theorem coproductIncl_presheaf_etale_general {I : Type v} [Small.{u} I]
    {Z : I → AlgSpace.{u}} {W : AlgSpace.{u}} (ι : ∀ i, Z i ⟶ W)
    (hι : IsColimit (Cofan.mk W ι)) (i : I) :
    MorphismProperty.presheaf @Etale (ι i).hom := by
  classical
  haveI : MorphismProperty.RespectsIso @Etale.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  -- The family, read in fppf sheaves on all schemes.
  let F : I → Sheaf Scheme.fppfTopology.{u} (Type u) :=
    fun j => ⟨(Z j).obj, (Z j).property.isSheaf⟩
  let H : Sheaf Scheme.fppfTopology.{u} (Type u) := ⟨W.obj, W.property.isSheaf⟩
  let legs : ∀ j, F j ⟶ H := fun j => ObjectProperty.homMk (ι j).hom
  have hH : IsColimit (Cofan.mk H legs) := sheafCofan_isColimit_of_algSpace ι hι
  -- Split off the `i`-th summand against the subsheaf generated by the others.
  have hbin : IsColimit (BinaryCofan.mk (legs i)
      (Stacks.AlgebraicGeometry.coproductComplementIncl (fun j => (legs j).hom) i)) :=
    Stacks.AlgebraicGeometry.isColimit_binaryCofan_coproductComplement legs hH i
  -- The characteristic map to `h_{S ⨿ S}` and its pullback square.
  let Iobj : Sheaf Scheme.fppfTopology.{u} (Type u) := Scheme.fppfTopology.{u}.yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}
  let Dobj : Sheaf Scheme.fppfTopology.{u} (Type u) := Scheme.fppfTopology.{u}.yoneda.obj (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u})
  have hT : IsTerminal Iobj := termScheme_isTerminal.isTerminalObj Scheme.fppfTopology.{u}.yoneda
  let f₀ : F i ⟶ Iobj := hT.from _
  let g₀ : Stacks.AlgebraicGeometry.coproductComplement (fun j => (legs j).hom) i ⟶ Iobj := hT.from _
  let cT : BinaryCofan Iobj Iobj := BinaryCofan.mk
    (Scheme.fppfTopology.{u}.yoneda.map (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _))
    (Scheme.fppfTopology.{u}.yoneda.map (@coprod.inr Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _))
  let e : H ⟶ Dobj := BinaryCofan.IsColimit.desc hbin (f₀ ≫ cT.inl) (g₀ ≫ cT.inr)
  -- Presentations, for the site argument proving the characteristic pullback square.
  have hexZ : ∀ j, ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ (Z j).obj), EtaleAtlas a :=
    fun j => (Z j).property.exists_etaleAtlas
  choose UZ aZ haZ using hexZ
  let πZ : ∀ j, EtalePresentation (Z j).obj := fun j => ⟨UZ j, aZ j, haZ j⟩
  have hexW : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ W.obj), EtaleAtlas a :=
    W.property.exists_etaleAtlas
  choose UW aW haW using hexW
  let πW : EtalePresentation W.obj := ⟨UW, aW, haW⟩
  -- Sections of `W` whose characteristic value lies in the first summand lift uniquely:
  -- checked on a big site containing the scheme, where the characteristic square is a
  -- pullback by extensivity of sheaves on that site.
  have hexunique : ∀ {T : Scheme.{u}} (w : W.obj.obj (op T)),
      e.hom.app (op T) w =
        (termScheme_isTerminal.from T) ≫ (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _) →
      ∃! x : (Z i).obj.obj (op T), (ι i).hom.app (op T) x = w := by
    intro T w hw
    let Sfun2 : Option (Option (Option (Option (Option I)))) → Scheme.{u} := fun s =>
      s.elim T (fun s' => s'.elim Stacks.AlgebraicGeometry.integerBase.{u} (fun s'' =>
        s''.elim (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}) (fun s''' =>
          s'''.elim πW.U (fun s'''' =>
            s''''.elim (∐ fun j => (πZ j).U) (fun j => (πZ j).U)))))
    haveI : Small.{u} (Option I) :=
      ⟨Option (Shrink (I)), ⟨Equiv.optionCongr (equivShrink (I))⟩⟩
    haveI : Small.{u} (Option (Option I)) :=
      ⟨Option (Shrink (Option I)), ⟨Equiv.optionCongr (equivShrink (Option I))⟩⟩
    haveI : Small.{u} (Option (Option (Option I))) :=
      ⟨Option (Shrink (Option (Option I))), ⟨Equiv.optionCongr (equivShrink (Option (Option I)))⟩⟩
    haveI : Small.{u} (Option (Option (Option (Option I)))) :=
      ⟨Option (Shrink (Option (Option (Option I)))), ⟨Equiv.optionCongr (equivShrink (Option (Option (Option I))))⟩⟩
    haveI : Small.{u} (Option (Option (Option (Option (Option I))))) :=
      ⟨Option (Shrink (Option (Option (Option (Option I))))), ⟨Equiv.optionCongr (equivShrink (Option (Option (Option (Option I)))))⟩⟩
    haveI : Small.{u} (Set.range Sfun2) :=
      small_of_surjective (f := Set.rangeFactorization Sfun2) (by
        rintro ⟨x, ⟨s, rfl⟩⟩
        exact ⟨s, rfl⟩)
    choose B hB using Stacks.AlgebraicGeometry.BigFppfSite.exists_containing (Set.range Sfun2)
    have hT : B.Contains T := hB _ ⟨none, rfl⟩
    have hS0 : B.Contains Stacks.AlgebraicGeometry.integerBase.{u} := hB _ ⟨some none, rfl⟩
    have hD : B.Contains (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}) := hB _ ⟨some (some none), rfl⟩
    have hπW : B.Contains πW.U := hB _ ⟨some (some (some none)), rfl⟩
    have hsigma : B.Contains (∐ fun j => (πZ j).U) :=
      hB _ ⟨some (some (some (some none))), rfl⟩
    have hπZ : ∀ j, B.Contains (πZ j).U :=
      fun j => hB _ ⟨some (some (some (some (some j)))), rfl⟩
    let JB := Stacks.AlgebraicGeometry.BigFppfOver.topology B Stacks.AlgebraicGeometry.integerBase.{u} hS0
    haveI : JB.Subcanonical := Stacks.AlgebraicGeometry.bigFppfOver_subcanonical B Stacks.AlgebraicGeometry.integerBase.{u} hS0
    haveI : CategoryTheory.EssentiallySmall.{u} (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase.{u} hS0) :=
      inferInstanceAs (CategoryTheory.EssentiallySmall.{u}
        (CostructuredArrow (𝟭 B.Schemes) (B.obj hS0)))
    haveI : CategoryTheory.HasSheafify JB (Type u) :=
      CategoryTheory.hasSheafifyEssentiallySmallSite.{_, _, _, _, u} JB _
    let FB : I → Sheaf JB (Type u) := fun j =>
      ⟨(spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (Z j).obj (termSchemeQ _)).toFunctor,
        isSheafSpaceRestrictionTerm B Stacks.AlgebraicGeometry.integerBase.{u} hS0 _ (Z j).property.isSheaf⟩
    let WB : Sheaf JB (Type u) :=
      ⟨(spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 W.obj (termSchemeQ _)).toFunctor,
        isSheafSpaceRestrictionTerm B Stacks.AlgebraicGeometry.integerBase.{u} hS0 _ W.property.isSheaf⟩
    let legsB : ∀ j, FB j ⟶ WB := fun j =>
      ObjectProperty.homMk (spaceRestrictionMap (ι j).hom (eq_termSchemeQ _ _))
    have hsite := siteCofan_isColimit ι hι πZ πW hS0 hπZ hπW hsigma
      (fun j => termSchemeQ (Z j).obj) (termSchemeQ W.obj)
    have hbinB := Stacks.AlgebraicGeometry.isColimit_binaryCofan_coproductComplement legsB hsite i
    let GB := Stacks.AlgebraicGeometry.coproductComplement (J := JB) (fun j => (legsB j).hom) i
    let inclB := Stacks.AlgebraicGeometry.coproductComplementIncl (J := JB) (fun j => (legsB j).hom) i
    let S0B : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase.{u} hS0 := Stacks.AlgebraicGeometry.BigFppfOver.terminalObj B Stacks.AlgebraicGeometry.integerBase.{u} hS0
    let DB : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase.{u} hS0 := Stacks.AlgebraicGeometry.BigFppfOver.doubleBase B Stacks.AlgebraicGeometry.integerBase.{u} hS0
    let IobjB : Sheaf JB (Type u) := JB.yoneda.obj S0B
    let DobjB : Sheaf JB (Type u) := JB.yoneda.obj DB
    have hTB : IsTerminal S0B := Over.mkIdTerminal
    have hTIs : IsTerminal IobjB := hTB.isTerminalObj JB.yoneda
    let inlB : S0B ⟶ DB := Stacks.AlgebraicGeometry.BigFppfOver.doubleBaseInl B Stacks.AlgebraicGeometry.integerBase.{u} hS0
    let inrB : S0B ⟶ DB := Stacks.AlgebraicGeometry.BigFppfOver.doubleBaseInr B Stacks.AlgebraicGeometry.integerBase.{u} hS0
    let cTB : BinaryCofan IobjB IobjB :=
      BinaryCofan.mk (JB.yoneda.map inlB) (JB.yoneda.map inrB)
    have hdoubleB : IsColimit cTB :=
      Stacks.AlgebraicGeometry.BigFppfOver.isColimit_yoneda_doubleBaseCofan B Stacks.AlgebraicGeometry.integerBase.{u} hS0
    -- Sections of the restricted yoneda presheaves are site homs over the base.
    let siteHomEquiv : ∀ (A : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase.{u} hS0)
        (Zobj : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase.{u} hS0) (Y : Scheme.{u})
        (hZy : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj Zobj = Y),
        (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (yoneda.obj Y) (termSchemeQ _)).toFunctor.obj (op A) ≃
          (A ⟶ Zobj) := by
      intro A Zobj Y hZy
      subst hZy
      exact { toFun := fun ⟨f, _⟩ => Over.homMk (ObjectProperty.homMk f) (by
                apply B.inclusion.map_injective
                exact IsTerminal.hom_ext termScheme_isTerminal _ _)
              invFun := fun g => ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).map g,
                (mem_spaceRestriction_iff B Stacks.AlgebraicGeometry.integerBase.{u} hS0 _ (termSchemeQ _) (op A) _).2
                  (IsTerminal.hom_ext termScheme_isTerminal _ _)⟩
              left_inv := fun ⟨f, hf⟩ => Subtype.ext rfl
              right_inv := fun g => by
                apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).map_injective
                simp }
    let isoPresheaf : ∀ (Zobj : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase.{u} hS0) (Y : Scheme.{u})
        (hZy : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj Zobj = Y),
        (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (yoneda.obj Y) (termSchemeQ _)).toFunctor ≅
          (JB.yoneda.obj Zobj).obj := by
      intro Zobj Y hZy
      subst hZy
      exact NatIso.ofComponents (fun A => Equiv.toIso (siteHomEquiv A.unop Zobj _ rfl)) (by
        intro A A' φ
        ext ⟨f, hf⟩
        apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).map_injective
        simp [siteHomEquiv, Functor.map_comp])
    let isoI : (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}) (termSchemeQ _)).toFunctor ≅
        IobjB.obj :=
      isoPresheaf S0B Stacks.AlgebraicGeometry.integerBase.{u} rfl
    let isoD : (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (yoneda.obj (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}))
        (termSchemeQ _)).toFunctor ≅ DobjB.obj :=
      isoPresheaf DB (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}) rfl
    have hisoInl : spaceRestrictionMap (B := B) (hS := hS0) (yoneda.map coprod.inl)
        (eq_termSchemeQ ((yoneda.map (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _)) ≫
            termSchemeQ (yoneda.obj (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}) : SchemePresheaf.{u}))
          (termSchemeQ (yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}))) ≫ isoD.hom =
        isoI.hom ≫ (JB.yoneda.map inlB).hom := by
      ext A ⟨f, hf⟩
      apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).map_injective
      simp [isoD, isoI, isoPresheaf, siteHomEquiv, inlB,
        Stacks.AlgebraicGeometry.BigFppfOver.doubleBaseInl_left_hom]
      rw [spaceRestrictionMap_app]
      rfl
    have hisoInr : spaceRestrictionMap (B := B) (hS := hS0) (yoneda.map coprod.inr)
        (eq_termSchemeQ ((yoneda.map (@coprod.inr Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _)) ≫
            termSchemeQ (yoneda.obj (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}) : SchemePresheaf.{u}))
          (termSchemeQ (yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}))) ≫ isoD.hom =
        isoI.hom ≫ (JB.yoneda.map inrB).hom := by
      ext A ⟨f, hf⟩
      apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).map_injective
      simp [isoD, isoI, isoPresheaf, siteHomEquiv, inrB,
        Stacks.AlgebraicGeometry.BigFppfOver.doubleBaseInr_left_hom]
      rw [spaceRestrictionMap_app]
      rfl
    -- The characteristic map in the site, from the restricted `e`.
    let f₀B : FB i ⟶ IobjB :=
      ObjectProperty.homMk (spaceRestrictionMap (B := B) (hS := hS0) f₀.hom (eq_termSchemeQ _ _) ≫ isoI.hom)
    let g₀B : GB ⟶ IobjB := hTIs.from GB
    let eB : WB ⟶ DobjB :=
      ObjectProperty.homMk (spaceRestrictionMap (B := B) (hS := hS0) e.hom (eq_termSchemeQ _ _) ≫ isoD.hom)
    have heB : eB = BinaryCofan.IsColimit.desc hbinB (f₀B ≫ cTB.inl) (g₀B ≫ cTB.inr) := by
      apply BinaryCofan.IsColimit.hom_ext hbinB
      · rw [BinaryCofan.IsColimit.inl_desc]
        apply Sheaf.hom_ext
        show spaceRestrictionMap (B := B) (hS := hS0) (ι i).hom
            (eq_termSchemeQ ((ι i).hom ≫ termSchemeQ W.obj) (termSchemeQ (Z i).obj)) ≫
          spaceRestrictionMap (B := B) (hS := hS0) e.hom
            (eq_termSchemeQ (e.hom ≫ termSchemeQ (yoneda.obj (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}) : SchemePresheaf.{u})) (termSchemeQ W.obj)) ≫
            isoD.hom =
          spaceRestrictionMap (B := B) (hS := hS0) f₀.hom (eq_termSchemeQ (f₀.hom ≫ termSchemeQ (yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u})) (termSchemeQ (Z i).obj)) ≫
            isoI.hom ≫ (JB.yoneda.map inlB).hom
        have h1 : (ι i).hom ≫ e.hom = f₀.hom ≫ (yoneda.map coprod.inl) :=
          congrArg (fun φ : F i ⟶ Dobj => φ.hom) (BinaryCofan.IsColimit.inl_desc hbin _ _)
        have hcomp : spaceRestrictionMap (B := B) (hS := hS0) (ι i).hom
              (eq_termSchemeQ ((ι i).hom ≫ termSchemeQ W.obj) (termSchemeQ (Z i).obj)) ≫
            spaceRestrictionMap (B := B) (hS := hS0) e.hom
              (eq_termSchemeQ (e.hom ≫ termSchemeQ (yoneda.obj (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}) :
                SchemePresheaf.{u})) (termSchemeQ W.obj)) =
          spaceRestrictionMap (B := B) (hS := hS0) f₀.hom
              (eq_termSchemeQ (f₀.hom ≫ termSchemeQ (yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}))
                (termSchemeQ (Z i).obj)) ≫
            spaceRestrictionMap (B := B) (hS := hS0) (yoneda.map coprod.inl)
              (eq_termSchemeQ ((yoneda.map (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _)) ≫
                termSchemeQ (yoneda.obj (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}) : SchemePresheaf.{u}))
                (termSchemeQ (yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}))) := by
          rw [spaceRestrictionMap_comp _ _ _ _ (eq_termSchemeQ _ _),
            spaceRestrictionMap_comp _ _ _ _ (eq_termSchemeQ _ _)]
          simp only [h1]
        calc spaceRestrictionMap (B := B) (hS := hS0) (ι i).hom
              (eq_termSchemeQ ((ι i).hom ≫ termSchemeQ W.obj) (termSchemeQ (Z i).obj)) ≫
            spaceRestrictionMap (B := B) (hS := hS0) e.hom
              (eq_termSchemeQ (e.hom ≫ termSchemeQ (yoneda.obj (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}) :
                SchemePresheaf.{u})) (termSchemeQ W.obj)) ≫ isoD.hom
            = (spaceRestrictionMap (B := B) (hS := hS0) f₀.hom
                (eq_termSchemeQ (f₀.hom ≫ termSchemeQ (yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}))
                  (termSchemeQ (Z i).obj)) ≫
              spaceRestrictionMap (B := B) (hS := hS0) (yoneda.map coprod.inl)
                (eq_termSchemeQ ((yoneda.map (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _)) ≫
                  termSchemeQ (yoneda.obj (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}) : SchemePresheaf.{u}))
                  (termSchemeQ (yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u})))) ≫ isoD.hom :=
              congrArg (· ≫ isoD.hom) hcomp
          _ = spaceRestrictionMap (B := B) (hS := hS0) f₀.hom
                (eq_termSchemeQ (f₀.hom ≫ termSchemeQ (yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}))
                  (termSchemeQ (Z i).obj)) ≫
              (spaceRestrictionMap (B := B) (hS := hS0) (yoneda.map coprod.inl)
                (eq_termSchemeQ ((yoneda.map (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _)) ≫
                  termSchemeQ (yoneda.obj (Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u}) : SchemePresheaf.{u}))
                  (termSchemeQ (yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}))) ≫ isoD.hom) :=
            Category.assoc _ _ _
          _ = spaceRestrictionMap (B := B) (hS := hS0) f₀.hom
                (eq_termSchemeQ (f₀.hom ≫ termSchemeQ (yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}))
                  (termSchemeQ (Z i).obj)) ≫ isoI.hom ≫
              (JB.yoneda.map inlB).hom := by
              simp only [hisoInl, Category.assoc]
      · rw [BinaryCofan.IsColimit.inr_desc]
        apply Sheaf.hom_ext
        apply Subfunctor.to_sheafify_lift_unique
        · exact (isSheaf_iff_isSheaf_of_type JB DobjB.obj).mp DobjB.property
        · ext A ⟨s, hs⟩
          have hs0 := hs
          rw [Stacks.AlgebraicGeometry.coproductComplementSubfunctor, Subfunctor.iSup_obj] at hs
          obtain ⟨⟨j, hj⟩, x, hx⟩ := Set.mem_iUnion.mp hs
          have hx1 : (ι j).hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop)) x.1 =
              s.1 := by
            have h2 := congrArg Subtype.val hx
            change ((spaceRestrictionMap (ι j).hom (eq_termSchemeQ _ _)).app A x).1 = s.1 at h2
            rwa [spaceRestrictionMap_app] at h2
          have hle : Subfunctor.range ((legs j).hom) ≤
              (Stacks.AlgebraicGeometry.coproductComplementSubfunctor (fun j => (legs j).hom) i).sheafify
                Scheme.fppfTopology.{u} := by
            apply le_trans _ (Subfunctor.le_sheafify _ _)
            exact le_iSup (fun k : {k // k ≠ i} => Subfunctor.range ((legs k.val).hom)) ⟨j, hj⟩
          have hgjfac : (ι j).hom =
              (Subfunctor.lift (ι j).hom hle :
                (Z j).obj ⟶ (Stacks.AlgebraicGeometry.coproductComplement (fun j => (legs j).hom) i).obj) ≫
                (Stacks.AlgebraicGeometry.coproductComplementIncl (fun j => (legs j).hom) i).hom :=
            (Subfunctor.lift_ι _ _).symm
          have hinr : (Stacks.AlgebraicGeometry.coproductComplementIncl (fun j => (legs j).hom) i).hom ≫
              e.hom = g₀.hom ≫ (yoneda.map coprod.inr) :=
            congrArg (fun φ : Stacks.AlgebraicGeometry.coproductComplement (fun j => (legs j).hom) i ⟶
              Dobj => φ.hom) (BinaryCofan.IsColimit.inr_desc hbin _ _)
          have step1 : (((Subfunctor.lift (ι j).hom hle) ≫
                (Stacks.AlgebraicGeometry.coproductComplementIncl (fun j => (legs j).hom) i).hom).app
                (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop)) x.1) = s.1 := by
            rw [← hgjfac]
            exact hx1
          have hL : e.hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop)) s.1 =
              termScheme_isTerminal.from _ ≫ (@coprod.inr Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _) := by
            calc e.hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop)) s.1
                = e.hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop))
                    (((Subfunctor.lift (ι j).hom hle) ≫
                      (Stacks.AlgebraicGeometry.coproductComplementIncl (fun j => (legs j).hom) i).hom).app
                      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop)) x.1) :=
                  congrArg (fun y => e.hom.app
                    (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop)) y) step1.symm
              _ = (((Stacks.AlgebraicGeometry.coproductComplementIncl (fun j => (legs j).hom) i).hom ≫
                    e.hom).app _ ((Subfunctor.lift (ι j).hom hle).app
                      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop)) x.1)) := rfl
              _ = ((g₀.hom ≫ (yoneda.map coprod.inr)).app _
                    ((Subfunctor.lift (ι j).hom hle).app
                      (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop)) x.1)) := by
                  rw [hinr]
              _ = termScheme_isTerminal.from _ ≫
                    (@coprod.inr Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _) := by
                  have hg0 : g₀.hom.app
                        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop))
                        ((Subfunctor.lift (ι j).hom hle).app
                          (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop)) x.1) =
                      termScheme_isTerminal.from
                        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop) :=
                    IsTerminal.hom_ext termScheme_isTerminal _ _
                  exact congrArg (· ≫ (@coprod.inr Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _)) hg0
          apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).map_injective
          simp [eB, isoD, isoPresheaf, siteHomEquiv, NatIso.ofComponents_hom_app, hL,
            Stacks.AlgebraicGeometry.BigFppfOver.doubleBaseInr_left_hom, Functor.map_comp,
            show ∀ f : A.unop ⟶ S0B, f = hTB.from A.unop from
              fun f => IsTerminal.hom_ext hTB f _,
            show ∀ f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop ⟶ Stacks.AlgebraicGeometry.integerBase.{u},
              f = termScheme_isTerminal.from _ from fun f => IsTerminal.hom_ext termScheme_isTerminal f _]
          change ((spaceRestrictionMap e.hom (eq_termSchemeQ _ _)).app A s).1 = _
          rw [spaceRestrictionMap_app]
          change e.hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop)) s.1 = _
          rw [hL]
          simp [g₀B, cTB, Stacks.AlgebraicGeometry.BigFppfOver.doubleBaseInr_left_hom, Functor.map_comp,
            show ∀ f : A.unop ⟶ S0B, f = hTB.from A.unop from
              fun f => IsTerminal.hom_ext hTB f _,
            show ∀ f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop ⟶ Stacks.AlgebraicGeometry.integerBase.{u},
              f = termScheme_isTerminal.from _ from fun f => IsTerminal.hom_ext termScheme_isTerminal f _]
          change _ = (Over.Hom.left ((yoneda.map inrB).app A
            ((hTIs.from GB).hom.app A ((Subfunctor.homOfLe _).app A ⟨s, hs0⟩)))).hom
          change _ = (Over.Hom.left
            (((hTIs.from GB).hom.app A ((Subfunctor.homOfLe _).app A ⟨s, hs0⟩)) ≫ inrB)).hom
          change _ = (Over.Hom.left
              ((hTIs.from GB).hom.app A ((Subfunctor.homOfLe _).app A ⟨s, hs0⟩))).hom ≫
            (Over.Hom.left inrB).hom
          have hinrB : (Over.Hom.left inrB).hom =
              (@coprod.inr Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _) :=
            Stacks.AlgebraicGeometry.BigFppfOver.doubleBaseInr_left_hom B Stacks.AlgebraicGeometry.integerBase.{u} hS0
          rw [hinrB]
          have hterm : (Over.Hom.left
                ((hTIs.from GB).hom.app A
                  ((Subfunctor.homOfLe (Subfunctor.le_sheafify _ _)).app A ⟨s, hs0⟩))).hom =
              termScheme_isTerminal.from ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj A.unop) := by
            exact IsTerminal.hom_ext termScheme_isTerminal _ _
          rw [hterm]
    have hpb₁B : IsPullback (legsB i) f₀B eB cTB.inl := by
      rw [heB]
      exact Stacks.AlgebraicGeometry.isPullback_inl_of_isColimit_binaryCofan hbinB cTB hdoubleB f₀B g₀B
    -- Evaluate at the site object of `T` and lift the section `w`.
    let AT : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase.{u} hS0 :=
      Stacks.AlgebraicGeometry.siteObject B Stacks.AlgebraicGeometry.integerBase.{u} hS0 hT (termScheme_isTerminal.from T)
    have heval := (hpb₁B.map (sheafToPresheaf JB (Type u))).map
      ((evaluation (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase.{u} hS0)ᵒᵖ (Type u)).obj (op AT))
    obtain ⟨-, hext, hexists⟩ := (Types.isPullback_iff _ _ _ _).mp heval
    have hmemw : w ∈ (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 W.obj (termSchemeQ _)).obj (op AT) :=
      (mem_spaceRestriction_iff B Stacks.AlgebraicGeometry.integerBase.{u} hS0 W.obj (termSchemeQ _) (op AT) w).2
        (IsTerminal.hom_ext termScheme_isTerminal _ _)
    have hcompat : eB.hom.app (op AT) ⟨w, hmemw⟩ =
        (JB.yoneda.map inlB).hom.app (op AT) (hTB.from AT) := by
      apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).map_injective
      simp [eB, isoD, isoPresheaf, siteHomEquiv, NatIso.ofComponents_hom_app,
        Stacks.AlgebraicGeometry.BigFppfOver.doubleBaseInl_left_hom, hw, Functor.map_comp,
        show ∀ f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase.{u} hS0).obj AT ⟶ Stacks.AlgebraicGeometry.integerBase.{u},
          f = termScheme_isTerminal.from _ from fun f => IsTerminal.hom_ext termScheme_isTerminal f _]
      rw [spaceRestrictionMap_app]
      have hinl : (Over.Hom.left inlB).hom =
          (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _) :=
        Stacks.AlgebraicGeometry.BigFppfOver.doubleBaseInl_left_hom B Stacks.AlgebraicGeometry.integerBase.{u} hS0
      rw [hinl]
      exact hw
    obtain ⟨z, hz1, hz2⟩ := hexists ⟨w, hmemw⟩ (hTB.from AT) hcompat
    refine ⟨z.1, ?_, ?_⟩
    · have h2 := congrArg Subtype.val hz1
      change ((spaceRestrictionMap (ι i).hom (eq_termSchemeQ _ _)).app (op AT) z).1 = w at h2
      rwa [spaceRestrictionMap_app] at h2
    · intro x' hx'
      have hmemx' : x' ∈ (spaceRestriction B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (Z i).obj (termSchemeQ _)).obj (op AT) :=
        (mem_spaceRestriction_iff B Stacks.AlgebraicGeometry.integerBase.{u} hS0 (Z i).obj (termSchemeQ _) (op AT) x').2
          (IsTerminal.hom_ext termScheme_isTerminal _ _)
      have hz'1 : (legsB i).hom.app (op AT) ⟨x', hmemx'⟩ = ⟨w, hmemw⟩ := by
        apply Subtype.ext
        change ((spaceRestrictionMap (ι i).hom (eq_termSchemeQ _ _)).app (op AT) ⟨x', hmemx'⟩).1 = w
        rw [spaceRestrictionMap_app]
        exact hx'
      have hz'2 : f₀B.hom.app (op AT) ⟨x', hmemx'⟩ = hTB.from AT :=
        IsTerminal.hom_ext hTB _ _
      have hzz' : z = ⟨x', hmemx'⟩ :=
        hext z ⟨x', hmemx'⟩ ⟨hz1.trans hz'1.symm, hz2.trans hz'2.symm⟩
      exact (congrArg Subtype.val hzz').symm
  have hpb₁ : IsPullback (legs i) f₀ e cT.inl := by
    refine IsPullback.of_isLimit'
      ⟨BinaryCofan.IsColimit.inl_desc hbin (f₀ ≫ cT.inl) (g₀ ≫ cT.inr)⟩ ?_
    apply isLimitOfReflects (sheafToPresheaf Scheme.fppfTopology.{u} (Type u))
    have hwsec : ∀ (s : PullbackCone e.hom (yoneda.map coprod.inl)) (U : Scheme.{u}ᵒᵖ)
        (sec : s.pt.obj U),
        e.hom.app U (s.fst.app U sec) =
          (termScheme_isTerminal.from U.unop) ≫
            (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _) := by
      intro s U sec
      have hwU := congrArg (fun φ => φ.app U sec) s.condition
      simp only [NatTrans.comp_app, types_comp_apply] at hwU
      rw [hwU]
      show (s.snd.app U sec) ≫ coprod.inl =
        termScheme_isTerminal.from U.unop ≫ (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _)
      congr 1
      exact IsTerminal.hom_ext termScheme_isTerminal _ _
    have heq : (legs i).hom ≫ e.hom = f₀.hom ≫ cT.inl.hom :=
      congrArg (fun φ : F i ⟶ Dobj => φ.hom)
        (BinaryCofan.IsColimit.inl_desc hbin (f₀ ≫ cT.inl) (g₀ ≫ cT.inr))
    let α : cospan e.hom cT.inl.hom ≅
        cospan e cT.inl ⋙ sheafToPresheaf Scheme.fppfTopology.{u} (Type u) :=
      NatIso.ofComponents (fun j => eqToIso (by rcases j with (⟨⟩ | ⟨⟨⟩⟩) <;> rfl))
        (by intro X Y f; cases f <;>
          simp [cospan_map_inl, cospan_map_inr, cospan_map_id] <;>
          try (rename_i j; cases j <;> simp [cospan_map_inl, cospan_map_inr, cospan_map_id]))
    exact (IsLimit.equivOfNatIsoOfIso α (PullbackCone.mk (legs i).hom f₀.hom heq)
      ((sheafToPresheaf Scheme.fppfTopology.{u} (Type u)).mapCone
        (CommSq.cone ⟨BinaryCofan.IsColimit.inl_desc hbin (f₀ ≫ cT.inl) (g₀ ≫ cT.inr)⟩))
      (Cone.ext (Iso.refl _) (by
        intro j
        cases j <;> simp [α, NatIso.ofComponents_hom_app] <;>
          rename_i val <;> cases val <;> simp [α, NatIso.ofComponents_hom_app])))
      (PullbackCone.IsLimit.mk heq
      (fun s : PullbackCone e.hom (yoneda.map coprod.inl) => NatTrans.mk (fun U => TypeCat.ofHom (fun sec =>
        Classical.choose (hexunique (s.fst.app U sec) (hwsec s U sec)))) (by
        intro U U' g
        ext sec
        apply (hexunique (s.fst.app U' (s.pt.map g sec)) (hwsec s U' _)).unique
        · exact (Classical.choose_spec (hexunique _ (hwsec s U' _))).1
        · calc (ι i).hom.app U'
                ((Z i).obj.map g (Classical.choose (hexunique (s.fst.app U sec) (hwsec s U sec))))
              = (W.obj.map g) ((ι i).hom.app U
                  (Classical.choose (hexunique (s.fst.app U sec) (hwsec s U sec)))) :=
              ((ι i).hom.naturality_apply g _)
            _ = (W.obj.map g) (s.fst.app U sec) :=
              congrArg _ (Classical.choose_spec (hexunique _ (hwsec s U sec))).1
            _ = s.fst.app U' (s.pt.map g sec) := (s.fst.naturality_apply g sec).symm))
      (fun s => by
        ext U sec
        exact (Classical.choose_spec (hexunique _ (hwsec s U sec))).1)
      (fun s => by
        ext U sec
        exact IsTerminal.hom_ext termScheme_isTerminal _ _)
      (fun s m hm1 hm2 => by
        ext U sec
        apply (hexunique (s.fst.app U sec) (hwsec s U sec)).unique
        · have h1 := congrArg (fun φ => φ.app U sec) hm1
          exact h1
        · exact (Classical.choose_spec (hexunique _ (hwsec s U sec))).1))
  refine MorphismProperty.relative.of_exists (fun a γ => ?_)
  -- The section `γ`, read in sheaves, and the induced map to `S ⨿ S`.
  let γS : Scheme.fppfTopology.{u}.yoneda.obj a ⟶ H :=
    (fullyFaithfulSheafToPresheaf Scheme.fppfTopology.{u} (Type u)).preimage γ
  have hγ : γS.hom = γ := rfl
  let d : a ⟶ Stacks.AlgebraicGeometry.integerBase.{u} ⨿ Stacks.AlgebraicGeometry.integerBase.{u} := Scheme.fppfTopology.{u}.yonedaEquiv (γS ≫ e)
  have hd : Scheme.fppfTopology.{u}.yoneda.map d = γS ≫ e :=
    Scheme.fppfTopology.{u}.yonedaEquiv.injective (Scheme.fppfTopology.{u}.yonedaEquiv_yoneda_map d)
  -- The representing scheme is the scheme-theoretic preimage of the first summand.
  let P : Scheme.{u} := pullback (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _) d
  let m : P ⟶ a := pullback.snd _ d
  let p : P ⟶ Stacks.AlgebraicGeometry.integerBase.{u} := pullback.fst _ d
  have hpb₂site : IsPullback p m (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _) d :=
    IsPullback.of_hasPullback _ _
  have hpb₂ : IsPullback (Scheme.fppfTopology.{u}.yoneda.map p) (Scheme.fppfTopology.{u}.yoneda.map m)
      (Scheme.fppfTopology.{u}.yoneda.map (@coprod.inl Scheme.{u} _ Stacks.AlgebraicGeometry.integerBase.{u} Stacks.AlgebraicGeometry.integerBase.{u} _)) (Scheme.fppfTopology.{u}.yoneda.map d) :=
    hpb₂site.map Scheme.fppfTopology.{u}.yoneda
  let f : Scheme.fppfTopology.{u}.yoneda.obj P ⟶ F i := hpb₁.isLimit.lift
    (PullbackCone.mk (Scheme.fppfTopology.{u}.yoneda.map m ≫ γS) (Scheme.fppfTopology.{u}.yoneda.map p) (by
      rw [Category.assoc, ← hd]
      exact hpb₂.w.symm))
  have hf₀ : f ≫ f₀ = Scheme.fppfTopology.{u}.yoneda.map p := PullbackCone.IsLimit.lift_snd _ _ _ _
  have hfH : f ≫ legs i = Scheme.fppfTopology.{u}.yoneda.map m ≫ γS := PullbackCone.IsLimit.lift_fst _ _ _ _
  have hpb : IsPullback f (Scheme.fppfTopology.{u}.yoneda.map m) (legs i) γS :=
    IsPullback.of_right (by rwa [hf₀, ← hd]) hfH hpb₁.flip
  have hpb' : IsPullback f.hom (yoneda.map m) (legs i).hom γ := by
    simpa [GrothendieckTopology.yonedaCompSheafToPresheaf, hγ] using
      hpb.map (sheafToPresheaf Scheme.fppfTopology.{u} (Type u))
  refine ⟨P, f.hom, m, hpb', ?_⟩
  haveI : IsOpenImmersion m :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb₂site inferInstance
  infer_instance

end HodgeAtoms.Stack
