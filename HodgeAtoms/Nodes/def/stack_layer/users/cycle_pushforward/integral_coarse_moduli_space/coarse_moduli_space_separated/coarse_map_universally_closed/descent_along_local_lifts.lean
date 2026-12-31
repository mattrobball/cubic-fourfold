module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Bicategory.Functor.Prelax
import TauCeti.CategoryTheory.Sites.Descent.Stackification.OfPseudofunctor.Universal
import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair

/-!
# Descent of a morphism of stacks along local lifts

A morphism `ψ : h_U ⟶ X` out of the stack of a scheme descends along a morphism
`a : h_U ⟶ F` of stacks in groupoids when every object of `F` lifts to `U` after a
flat, locally finitely presented surjective base change, and the values of `ψ` on two
points of `U` with isomorphic images in `F` are identified by a natural,
cocycle-satisfying assignment `θ`. This is a step of
`finiteInertia_sliceQuotientMapDescent`: an adaptation of
`def.stack_layer.stacks_bridge.stack_morphism_descent` (descent along an atlas into an
algebraic stack over a base scheme) to the generality needed there -- stacks in
groupoids on all schemes, no base scheme, no algebraicity hypothesis on the target,
and local flat locally finitely presented surjective lifts in place of a global atlas.
The proof route is the stack condition for the target: descent data (Stacks Project,
Definition 8.3.1, Tag 026B), effective by Definition 8.5.1, Tag 02ZI (see also
Definition 8.4.1, Tag 026F). No Stacks Project tag states this exact generality, and
none is claimed to.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

universe v w u'

/-- The pseudofunctor induced by a strong transformation `η : P ⟶ Q` on objects:
its fibre over `a` is the category induced on the objects of `P` over `a` by the
component functor of `η`, so a morphism is a morphism in the fibre of `Q` between
the images; pullback is defined by conjugating with the naturality isomorphisms of
`η`, and the coherence isomorphisms are transported from those of `P` through `η`. -/
private def inducedPf {C : Type w} [Category.{v, w} C]
    {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u'}}
    (η : Pseudofunctor.StrongTrans P Q) :
    Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u'} where
  obj a := Cat.of (InducedCategory (Q.obj a).α (fun x => (η.app a).toFunctor.obj x))
  map {a b} f := ({
    obj := fun x => (P.map f).toFunctor.obj x
    map := fun {x y} φ => InducedCategory.homMk
      ((η.naturality f).hom.toNatTrans.app x ≫ (Q.map f).toFunctor.map φ.hom ≫
        (η.naturality f).inv.toNatTrans.app y)
    map_id := by
      intro x
      ext
      simp
    map_comp := by
      intro x y z φ ψ
      ext
      simp } :
      InducedCategory (Q.obj a).α (fun x => (η.app a).toFunctor.obj x) ⥤
        InducedCategory (Q.obj b).α (fun x => (η.app b).toFunctor.obj x)).toCatHom
  map₂ {a b} {f g} h := eqToHom (by rw [LocallyDiscrete.eq_of_hom h])
  map₂_id f := rfl
  map₂_comp η₁ η₂ := by
    have h1 := LocallyDiscrete.eq_of_hom η₁
    have h2 := LocallyDiscrete.eq_of_hom η₂
    subst h1; subst h2
    simp
  mapId a := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => InducedCategory.isoMk
      ((η.app a).toFunctor.mapIso ((Cat.Hom.toNatIso (P.mapId a)).app x)))
    (by
      intro x y φ
      apply InducedCategory.hom_ext
      show ((η.naturality (𝟙 a)).hom.toNatTrans.app x ≫
          (Q.map (𝟙 a)).toFunctor.map φ.hom ≫
          (η.naturality (𝟙 a)).inv.toNatTrans.app y) ≫
          (η.app a).toFunctor.map ((P.mapId a).hom.toNatTrans.app y) =
        (η.app a).toFunctor.map ((P.mapId a).hom.toNatTrans.app x) ≫ φ.hom
      have h_id : ∀ z, (η.naturality (𝟙 a)).hom.toNatTrans.app z ≫
          (Q.mapId a).hom.toNatTrans.app ((η.app a).toFunctor.obj z) =
          (η.app a).toFunctor.map ((P.mapId a).hom.toNatTrans.app z) := by
        intro z
        have h := congrArg (fun α => α.toNatTrans.app z) (η.naturality_id a)
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app] at h
        simpa using h
      have key : ∀ z, (η.naturality (𝟙 a)).inv.toNatTrans.app z ≫
          (η.app a).toFunctor.map ((P.mapId a).hom.toNatTrans.app z) =
          (Q.mapId a).hom.toNatTrans.app ((η.app a).toFunctor.obj z) := by
        intro z
        rw [← h_id z]
        simp only [← Category.assoc, ← Cat.Hom.toNatIso_inv, ← Cat.Hom.toNatIso_hom,
          Iso.inv_hom_id_app, Category.id_comp]
      calc ((η.naturality (𝟙 a)).hom.toNatTrans.app x ≫
            (Q.map (𝟙 a)).toFunctor.map φ.hom ≫
            (η.naturality (𝟙 a)).inv.toNatTrans.app y) ≫
            (η.app a).toFunctor.map ((P.mapId a).hom.toNatTrans.app y)
          = (η.naturality (𝟙 a)).hom.toNatTrans.app x ≫
            (Q.map (𝟙 a)).toFunctor.map φ.hom ≫
            ((η.naturality (𝟙 a)).inv.toNatTrans.app y ≫
              (η.app a).toFunctor.map ((P.mapId a).hom.toNatTrans.app y)) := by
            simp only [Category.assoc]
        _ = (η.naturality (𝟙 a)).hom.toNatTrans.app x ≫
            (Q.map (𝟙 a)).toFunctor.map φ.hom ≫
            (Q.mapId a).hom.toNatTrans.app ((η.app a).toFunctor.obj y) := by
            rw [key y]
        _ = (η.naturality (𝟙 a)).hom.toNatTrans.app x ≫
            ((Q.map (𝟙 a)).toFunctor.map φ.hom ≫
              (Q.mapId a).hom.toNatTrans.app ((η.app a).toFunctor.obj y)) := by
            simp only [Category.assoc]
        _ = (η.naturality (𝟙 a)).hom.toNatTrans.app x ≫
            ((Q.mapId a).hom.toNatTrans.app ((η.app a).toFunctor.obj x) ≫ φ.hom) := by
            rw [(Q.mapId a).hom.toNatTrans.naturality φ.hom]; rfl
        _ = ((η.naturality (𝟙 a)).hom.toNatTrans.app x ≫
            (Q.mapId a).hom.toNatTrans.app ((η.app a).toFunctor.obj x)) ≫ φ.hom := by
            simp only [Category.assoc]
        _ = (η.app a).toFunctor.map ((P.mapId a).hom.toNatTrans.app x) ≫ φ.hom := by
            rw [h_id x]))
  mapComp {a b c} f g := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => InducedCategory.isoMk
      ((η.app c).toFunctor.mapIso ((Cat.Hom.toNatIso (P.mapComp f g)).app x)))
    (by
      intro x y φ
      apply InducedCategory.hom_ext
      show ((η.naturality (f ≫ g)).hom.toNatTrans.app x ≫
          (Q.map (f ≫ g)).toFunctor.map φ.hom ≫
          (η.naturality (f ≫ g)).inv.toNatTrans.app y) ≫
          (η.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app y) =
        (η.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app x) ≫
          ((η.naturality g).hom.toNatTrans.app ((P.map f).toFunctor.obj x) ≫
            (Q.map g).toFunctor.map
              ((η.naturality f).hom.toNatTrans.app x ≫
                (Q.map f).toFunctor.map φ.hom ≫
                (η.naturality f).inv.toNatTrans.app y) ≫
            (η.naturality g).inv.toNatTrans.app ((P.map f).toFunctor.obj y))
      have hcomp : ∀ z, (η.naturality (f ≫ g)).hom.toNatTrans.app z ≫
          (Q.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj z) =
          (η.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app z) ≫
            (η.naturality g).hom.toNatTrans.app ((P.map f).toFunctor.obj z) ≫
            (Q.map g).toFunctor.map ((η.naturality f).hom.toNatTrans.app z) := by
        intro z
        have h := congrArg (fun α => α.toNatTrans.app z) (η.naturality_comp f g)
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.associator_hom_app, Cat.associator_inv_app] at h
        simpa using h
      have key : ∀ z, (η.naturality (f ≫ g)).inv.toNatTrans.app z ≫
          (η.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app z) =
          (Q.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj z) ≫
            (Q.map g).toFunctor.map ((η.naturality f).inv.toNatTrans.app z) ≫
            (η.naturality g).inv.toNatTrans.app ((P.map f).toFunctor.obj z) := by
        intro z
        have htmp : (η.naturality (f ≫ g)).hom.toNatTrans.app z ≫
            ((Q.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj z) ≫
              (Q.map g).toFunctor.map ((η.naturality f).inv.toNatTrans.app z) ≫
              (η.naturality g).inv.toNatTrans.app ((P.map f).toFunctor.obj z)) =
            (η.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app z) := by
          calc (η.naturality (f ≫ g)).hom.toNatTrans.app z ≫
                ((Q.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj z) ≫
                  (Q.map g).toFunctor.map ((η.naturality f).inv.toNatTrans.app z) ≫
                  (η.naturality g).inv.toNatTrans.app ((P.map f).toFunctor.obj z))
              = ((η.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app z) ≫
                  (η.naturality g).hom.toNatTrans.app ((P.map f).toFunctor.obj z) ≫
                  (Q.map g).toFunctor.map ((η.naturality f).hom.toNatTrans.app z)) ≫
                (Q.map g).toFunctor.map ((η.naturality f).inv.toNatTrans.app z) ≫
                (η.naturality g).inv.toNatTrans.app ((P.map f).toFunctor.obj z) := by
                simp only [← Category.assoc, hcomp z]
            _ = (η.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app z) := by
                simp only [Category.assoc, ← Functor.map_comp_assoc, ← Cat.Hom.toNatIso_hom,
                  ← Cat.Hom.toNatIso_inv, Iso.hom_inv_id_app, Cat.Hom.comp_obj]
                erw [CategoryTheory.Functor.map_id]
                simp only [Category.id_comp, Iso.hom_inv_id_app]
                exact Category.comp_id _
        have h2 := (Iso.eq_inv_comp ((Cat.Hom.toNatIso (η.naturality (f ≫ g))).app z)).mpr htmp
        simpa using h2.symm
      calc ((η.naturality (f ≫ g)).hom.toNatTrans.app x ≫
            (Q.map (f ≫ g)).toFunctor.map φ.hom ≫
            (η.naturality (f ≫ g)).inv.toNatTrans.app y) ≫
            (η.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app y)
          = (η.naturality (f ≫ g)).hom.toNatTrans.app x ≫
            (Q.map (f ≫ g)).toFunctor.map φ.hom ≫
            ((η.naturality (f ≫ g)).inv.toNatTrans.app y ≫
              (η.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app y)) := by
            simp only [Category.assoc]
        _ = (η.naturality (f ≫ g)).hom.toNatTrans.app x ≫
            (Q.map (f ≫ g)).toFunctor.map φ.hom ≫
            ((Q.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj y) ≫
              (Q.map g).toFunctor.map ((η.naturality f).inv.toNatTrans.app y) ≫
              (η.naturality g).inv.toNatTrans.app ((P.map f).toFunctor.obj y)) := by
            rw [key y]
        _ = (η.naturality (f ≫ g)).hom.toNatTrans.app x ≫
            ((Q.map (f ≫ g)).toFunctor.map φ.hom ≫
              (Q.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj y)) ≫
            (Q.map g).toFunctor.map ((η.naturality f).inv.toNatTrans.app y) ≫
            (η.naturality g).inv.toNatTrans.app ((P.map f).toFunctor.obj y) := by
            simp only [Category.assoc]
        _ = (η.naturality (f ≫ g)).hom.toNatTrans.app x ≫
            ((Q.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj x) ≫
              (Q.map g).toFunctor.map ((Q.map f).toFunctor.map φ.hom)) ≫
            (Q.map g).toFunctor.map ((η.naturality f).inv.toNatTrans.app y) ≫
            (η.naturality g).inv.toNatTrans.app ((P.map f).toFunctor.obj y) := by
            rw [(Q.mapComp f g).hom.toNatTrans.naturality φ.hom]; rfl
        _ = ((η.naturality (f ≫ g)).hom.toNatTrans.app x ≫
            (Q.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj x)) ≫
            (Q.map g).toFunctor.map ((Q.map f).toFunctor.map φ.hom) ≫
            (Q.map g).toFunctor.map ((η.naturality f).inv.toNatTrans.app y) ≫
            (η.naturality g).inv.toNatTrans.app ((P.map f).toFunctor.obj y) := by
            simp only [Category.assoc]
        _ = ((η.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app x) ≫
            (η.naturality g).hom.toNatTrans.app ((P.map f).toFunctor.obj x) ≫
            (Q.map g).toFunctor.map ((η.naturality f).hom.toNatTrans.app x)) ≫
            (Q.map g).toFunctor.map ((Q.map f).toFunctor.map φ.hom) ≫
            (Q.map g).toFunctor.map ((η.naturality f).inv.toNatTrans.app y) ≫
            (η.naturality g).inv.toNatTrans.app ((P.map f).toFunctor.obj y) := by
            rw [hcomp x]
        _ = (η.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app x) ≫
            ((η.naturality g).hom.toNatTrans.app ((P.map f).toFunctor.obj x) ≫
              (Q.map g).toFunctor.map
                ((η.naturality f).hom.toNatTrans.app x ≫
                  (Q.map f).toFunctor.map φ.hom ≫
                  (η.naturality f).inv.toNatTrans.app y) ≫
              (η.naturality g).inv.toNatTrans.app ((P.map f).toFunctor.obj y)) := by
            simp [Category.assoc]))
  map₂_whisker_left := by
    intro a b c f g h η'
    have hη := LocallyDiscrete.eq_of_hom η'
    subst hη
    simp [← NatTrans.toCatHom₂_comp]
  map₂_whisker_right := by
    intro a b c f g η' h
    have hη := LocallyDiscrete.eq_of_hom η'
    subst hη
    simp [← NatTrans.toCatHom₂_comp]
  map₂_associator f g h := by
    ext x
    apply InducedCategory.hom_ext
    have hP := congrArg (fun α => α.toNatTrans.app x) (P.map₂_associator f g h)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app] at hP
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
      InducedCategory.isoMk_hom, InducedCategory.homMk_hom, Cat.eqToHom_app,
      InducedCategory.comp_hom]
    simp
    show _ = (η.app _).toFunctor.map ((P.mapComp (f ≫ g) h).hom.toNatTrans.app x) ≫
        ((η.naturality h).hom.toNatTrans.app ((P.map (f ≫ g)).toFunctor.obj x) ≫
          (Q.map h).toFunctor.map ((η.app _).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app x)) ≫
          (η.naturality h).inv.toNatTrans.app ((P.map g).toFunctor.obj ((P.map f).toFunctor.obj x))) ≫
        ((η.app _).toFunctor.map ((P.mapComp g h).inv.toNatTrans.app ((P.map f).toFunctor.obj x)) ≫
          (η.app _).toFunctor.map ((P.mapComp f (g ≫ h)).inv.toNatTrans.app x))
    simp only [Category.assoc]
    erw [← (Cat.Hom.toNatIso (η.naturality h)).hom.naturality_assoc
      ((P.mapComp f g).hom.toNatTrans.app x)
      ((η.naturality h).inv.toNatTrans.app ((P.map g).toFunctor.obj ((P.map f).toFunctor.obj x)) ≫
        (η.app _).toFunctor.map ((P.mapComp g h).inv.toNatTrans.app ((P.map f).toFunctor.obj x)) ≫
        (η.app _).toFunctor.map ((P.mapComp f (g ≫ h)).inv.toNatTrans.app x))]
    simp only [Cat.comp_eq_comp, Functor.comp_map, Functor.comp_obj, ← Cat.Hom.toNatIso_hom,
      ← Cat.Hom.toNatIso_inv, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
      ← Functor.map_comp]
    have e1 : (η.app _).toFunctor.map ((P.mapComp (f ≫ g) h).hom.toNatTrans.app x ≫
        (P.map h).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app x) ≫
        (P.mapComp g h).inv.toNatTrans.app ((P.map f).toFunctor.obj x) ≫
        (P.mapComp f (g ≫ h)).inv.toNatTrans.app x) =
        (η.app _).toFunctor.map ((P.map₂ (α_ f g h).hom).toNatTrans.app x) := by
      rw [hP]
      simp
    erw [e1]
    have key : ∀ (b : LocallyDiscrete Cᵒᵖ) {X Y : (P.obj b).α} (h : X = Y),
        (η.app b).toFunctor.map (eqToHom h) =
          eqToHom (congrArg (η.app b).toFunctor.obj h) := by
      intro b X Y h
      subst h
      simp
    have h2 : (P.map₂ (α_ f g h).hom).toNatTrans.app x =
        eqToHom (congrArg (fun F => F.toFunctor.obj x)
          (congrArg P.map (LocallyDiscrete.eq_of_hom (α_ f g h).hom))) := by
      rw [show (α_ f g h).hom = eqToHom (LocallyDiscrete.eq_of_hom (α_ f g h).hom) from rfl]
      rw [CategoryTheory.PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
    rw [h2, key]
  map₂_left_unitor f := by
    ext x
    apply InducedCategory.hom_ext
    have hP := congrArg (fun α => α.toNatTrans.app x) (P.map₂_left_unitor f)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app] at hP
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
      InducedCategory.isoMk_hom, InducedCategory.homMk_hom, Cat.eqToHom_app,
      InducedCategory.comp_hom]
    simp
    erw [← (Cat.Hom.toNatIso (η.naturality f)).hom.naturality_assoc
      ((P.mapId _).hom.toNatTrans.app x) ((η.naturality f).inv.toNatTrans.app x)]
    simp only [Cat.comp_eq_comp, Functor.comp_map, Cat.id_eq_id, Functor.id_obj, ← Cat.Hom.toNatIso_hom,
      ← Cat.Hom.toNatIso_inv, Iso.hom_inv_id_app, Category.comp_id, ← Functor.map_comp]
    have e1 : (η.app _).toFunctor.map ((P.mapComp (𝟙 _) f).hom.toNatTrans.app x ≫
        (P.map f).toFunctor.map ((P.mapId _).hom.toNatTrans.app x)) =
        (η.app _).toFunctor.map ((P.map₂ (λ_ f).hom).toNatTrans.app x) := by
      rw [hP]
      simp
    erw [e1]
    have key : ∀ (b : LocallyDiscrete Cᵒᵖ) {X Y : (P.obj b).α} (h : X = Y),
        (η.app b).toFunctor.map (eqToHom h) =
          eqToHom (congrArg (η.app b).toFunctor.obj h) := by
      intro b X Y h
      subst h
      simp
    have h2 : (P.map₂ (λ_ f).hom).toNatTrans.app x =
        eqToHom (congrArg (fun F => F.toFunctor.obj x)
          (congrArg P.map (LocallyDiscrete.eq_of_hom (λ_ f).hom))) := by
      rw [show (λ_ f).hom = eqToHom (LocallyDiscrete.eq_of_hom (λ_ f).hom) from rfl]
      rw [CategoryTheory.PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
    rw [h2, key]
  map₂_right_unitor f := by
    ext x
    apply InducedCategory.hom_ext
    have hP := congrArg (fun α => α.toNatTrans.app x) (P.map₂_right_unitor f)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app] at hP
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
      InducedCategory.isoMk_hom, InducedCategory.homMk_hom, Cat.eqToHom_app,
      InducedCategory.comp_hom]
    simp
    rw [← Functor.map_comp]
    have e1 : (η.app _).toFunctor.map ((P.mapComp f (𝟙 _)).hom.toNatTrans.app x ≫
        (P.mapId _).hom.toNatTrans.app ((P.map f).toFunctor.obj x)) =
        (η.app _).toFunctor.map ((P.map₂ (ρ_ f).hom).toNatTrans.app x) := by
      rw [hP]
      simp
    erw [e1]
    have key : ∀ (b : LocallyDiscrete Cᵒᵖ) {X Y : (P.obj b).α} (h : X = Y),
        (η.app b).toFunctor.map (eqToHom h) =
          eqToHom (congrArg (η.app b).toFunctor.obj h) := by
      intro b X Y h
      subst h
      simp
    have h2 : (P.map₂ (ρ_ f).hom).toNatTrans.app x =
        eqToHom (congrArg (fun F => F.toFunctor.obj x)
          (congrArg P.map (LocallyDiscrete.eq_of_hom (ρ_ f).hom))) := by
      rw [show (ρ_ f).hom = eqToHom (LocallyDiscrete.eq_of_hom (ρ_ f).hom) from rfl]
      rw [CategoryTheory.PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
    rw [h2, key]

/-- The inclusion of the induced pseudofunctor of `a` into `F`: over a scheme `T` it is
the induced functor sending a point of `U` over `T` to its image under `a`, and a morphism
in the induced category (a morphism in `F` between images) to itself. Its naturality
isomorphisms are those of `a`. -/
private noncomputable def jTrans {F : StackInGroupoids.{u}} {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) F) :
    (inducedPf a).StrongTrans F.toSchPseudofunctor where
  app T := (CategoryTheory.inducedFunctor (fun x => (a.app T).toFunctor.obj x)).toCatHom
  naturality {s t} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => (Cat.Hom.toNatIso (a.naturality f)).app x)
    (by
      intro x y φ
      show ((a.naturality f).hom.toNatTrans.app x ≫
          (F.toSchPseudofunctor.map f).toFunctor.map φ.hom ≫
          (a.naturality f).inv.toNatTrans.app y) ≫
          (a.naturality f).hom.toNatTrans.app y =
        (a.naturality f).hom.toNatTrans.app x ≫
          (F.toSchPseudofunctor.map f).toFunctor.map φ.hom
      have hinv : (a.naturality f).inv.toNatTrans.app y ≫
            (a.naturality f).hom.toNatTrans.app y = 𝟙 _ := by
          have h := (Cat.Hom.toNatIso (a.naturality f)).inv_hom_id_app y
          simpa only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv] using h
      simp only [Category.assoc, hinv]
      erw [Category.comp_id]))
  naturality_naturality {s t} {f g} η := by
    have hη := LocallyDiscrete.eq_of_hom η
    subst hη
    have hηid : η = 𝟙 f := Subsingleton.elim _ _
    subst hηid
    ext x
    simp only [Cat.Hom₂.comp_app, PrelaxFunctor.map₂_id]
    erw [Cat.whiskerRight_app, Cat.whiskerLeft_app, Cat.Hom₂.id_app, Cat.Hom₂.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  naturality_id T := by
    ext x
    have h := congrArg (fun α => α.toNatTrans.app x) (a.naturality_id T)
    dsimp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, Category.comp_id,
      Category.id_comp, CategoryTheory.inducedFunctor_map, InducedCategory.isoMk_hom] at h ⊢
    exact h
  naturality_comp {s t r} f g := by
    ext x
    have h := congrArg (fun α => α.toNatTrans.app x) (a.naturality_comp f g)
    dsimp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Category.comp_id,
      Category.id_comp, CategoryTheory.inducedFunctor_map, InducedCategory.isoMk_hom] at h ⊢
    exact h

/-- The strong transformation from the induced pseudofunctor of `a` to `X` given by
`θ`: over a scheme `T` it sends a point of `U` over `T` to its image under `ψ`, and a
morphism in the induced category (an isomorphism in `F` between images under `a`) to
`θ` of that isomorphism. -/
private noncomputable def tTrans {F X : StackInGroupoids.{u}} {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) F)
    (ψ : StackInGroupoids.Hom (schemeStack U) X)
    (θ : ∀ {T : Scheme.{u}}
      {a₁ b₁ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))},
      ((a.app (.mk (op T))).toFunctor.obj a₁ ≅
        (a.app (.mk (op T))).toFunctor.obj b₁) →
      ((ψ.app (.mk (op T))).toFunctor.obj a₁ ≅
        (ψ.app (.mk (op T))).toFunctor.obj b₁))
    (hθnat : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {a₁ b₁ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (a.app (.mk (op T))).toFunctor.obj a₁ ≅
        (a.app (.mk (op T))).toFunctor.obj b₁),
      ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a₁).hom ≫
        ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ e).hom) =
      (θ ((Cat.Hom.toNatIso (a.naturality f.op.toLoc)).app a₁ ≪≫
        ((F.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
        ((Cat.Hom.toNatIso (a.naturality f.op.toLoc)).app b₁).symm)).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b₁).hom)
    (hθcoc : ∀ {T : Scheme.{u}}
      {a₁ b₁ c₁ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))}
      (e₁ : (a.app (.mk (op T))).toFunctor.obj a₁ ≅
        (a.app (.mk (op T))).toFunctor.obj b₁)
      (e₂ : (a.app (.mk (op T))).toFunctor.obj b₁ ≅
        (a.app (.mk (op T))).toFunctor.obj c₁),
      θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂) :
    (inducedPf a).StrongTrans X.toSchPseudofunctor where
  app T := ({
    obj := fun x => (ψ.app T).toFunctor.obj x
    map := fun {x y} φ => (θ (asIso φ.hom)).hom
    map_id := by
      intro x
      have hθrefl : (θ (Iso.refl ((a.app _).toFunctor.obj x))).hom =
          𝟙 ((ψ.app _).toFunctor.obj x) := by
        have h := congrArg Iso.hom (hθcoc (Iso.refl ((a.app _).toFunctor.obj x))
          (Iso.refl ((a.app _).toFunctor.obj x)))
        simp only [Iso.refl_trans, Iso.trans_hom, Category.comp_id] at h
        apply (cancel_epi (θ (Iso.refl ((a.app _).toFunctor.obj x))).hom).mp
        rw [Category.comp_id]
        exact h.symm
      have h1 : asIso (𝟙 ((a.app _).toFunctor.obj x)) = Iso.refl _ := by
        ext
        rfl
      show (θ (asIso (𝟙 ((a.app _).toFunctor.obj x)))).hom =
        𝟙 ((ψ.app _).toFunctor.obj x)
      rw [h1]
      exact hθrefl
    map_comp := by
      intro x y z φ ψ'
      have h2 : asIso (φ.hom ≫ ψ'.hom) =
          asIso φ.hom ≪≫ asIso ψ'.hom := by
        ext
        rfl
      show (θ (asIso (φ.hom ≫ ψ'.hom))).hom =
        (θ (asIso φ.hom)).hom ≫ (θ (asIso ψ'.hom)).hom
      rw [h2]
      exact congrArg Iso.hom (hθcoc (asIso φ.hom) (asIso ψ'.hom)) } :
    ((inducedPf a).obj T).α ⥤ (X.toSchPseudofunctor.obj T).α).toCatHom
  naturality {s t} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => (Cat.Hom.toNatIso (ψ.naturality f)).app x)
    (by
      intro x y φ
      show (θ (asIso
          ((a.naturality f).hom.toNatTrans.app x ≫
            (F.toSchPseudofunctor.map f).toFunctor.map φ.hom ≫
            (a.naturality f).inv.toNatTrans.app y))).hom ≫
          (ψ.naturality f).hom.toNatTrans.app y =
        (ψ.naturality f).hom.toNatTrans.app x ≫
          (X.toSchPseudofunctor.map f).toFunctor.map
            ((θ (asIso φ.hom)).hom)
      have h3 : asIso
          ((a.naturality f).hom.toNatTrans.app x ≫
            (F.toSchPseudofunctor.map f).toFunctor.map φ.hom ≫
            (a.naturality f).inv.toNatTrans.app y) =
          (Cat.Hom.toNatIso (a.naturality f)).app x ≪≫
            (F.toSchPseudofunctor.map f).toFunctor.mapIso (asIso φ.hom) ≪≫
            ((Cat.Hom.toNatIso (a.naturality f)).app y).symm := by
        ext
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom,
          ← Cat.Hom.toNatIso_hom, ← Cat.Hom.toNatIso_inv]
        rfl
      rw [h3]
      exact (hθnat f.as.unop (asIso φ.hom)).symm))
  naturality_naturality {s t} {f g} η := by
    have hη := LocallyDiscrete.eq_of_hom η
    subst hη
    have hηid : η = 𝟙 f := Subsingleton.elim _ _
    subst hηid
    ext x
    simp only [Cat.Hom₂.comp_app, PrelaxFunctor.map₂_id]
    erw [Cat.whiskerRight_app, Cat.whiskerLeft_app, Cat.Hom₂.id_app, Cat.Hom₂.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  naturality_id T := by
    have hθrefl : ∀ {T' : Scheme.{u}}
        (x : (schemeStack U).toSchPseudofunctor.obj (.mk (op T'))),
        (θ (Iso.refl ((a.app (.mk (op T'))).toFunctor.obj x))).hom =
          𝟙 ((ψ.app (.mk (op T'))).toFunctor.obj x) := by
      intro T' x
      have h := congrArg Iso.hom (hθcoc (Iso.refl ((a.app (.mk (op T'))).toFunctor.obj x))
        (Iso.refl ((a.app (.mk (op T'))).toFunctor.obj x)))
      simp only [Iso.refl_trans, Iso.trans_hom, Category.comp_id] at h
      apply (cancel_epi (θ (Iso.refl ((a.app (.mk (op T'))).toFunctor.obj x))).hom).mp
      rw [Category.comp_id]
      exact h.symm
    have hθφ : ∀ {T' : Scheme.{u}}
        {x y : (schemeStack U).toSchPseudofunctor.obj (.mk (op T'))} (φ : x ⟶ y),
        (θ (asIso ((a.app (.mk (op T'))).toFunctor.map φ))).hom =
          (ψ.app (.mk (op T'))).toFunctor.map φ := by
      intro T' x y φ
      haveI : CategoryTheory.IsDiscrete
          ((schemeStack U).toSchPseudofunctor.obj (.mk (op T'))) :=
        CategoryTheory.Pseudofunctor.isDiscrete_ofPresheaf_obj _ _
      obtain rfl := IsDiscrete.eq_of_hom φ
      obtain rfl : φ = 𝟙 _ := Subsingleton.elim _ _
      simp only [CategoryTheory.Functor.map_id]
      have h1 : asIso (𝟙 ((a.app (.mk (op T'))).toFunctor.obj x)) = Iso.refl _ := by
        ext
        rfl
      rw [h1]
      exact hθrefl x
    ext x
    have h' : (ψ.naturality (𝟙 T)).hom.toNatTrans.app x ≫
        (X.toSchPseudofunctor.mapId T).hom.toNatTrans.app
          ((ψ.app (.mk (op T.as.unop))).toFunctor.obj x) =
      (ψ.app (.mk (op T.as.unop))).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapId (.mk (op T.as.unop))).hom.toNatTrans.app x) ≫
        𝟙 _ ≫ 𝟙 _ :=
      congrArg (fun α => α.toNatTrans.app x) (ψ.naturality_id T)
    show (ψ.naturality (𝟙 T)).hom.toNatTrans.app x ≫
        (X.toSchPseudofunctor.mapId T).hom.toNatTrans.app
          ((ψ.app (.mk (op T.as.unop))).toFunctor.obj x) =
      (θ (asIso ((a.app (.mk (op T.as.unop))).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapId (.mk (op T.as.unop))).hom.toNatTrans.app x)))).hom ≫
        𝟙 _ ≫ 𝟙 _
    rw [hθφ]
    exact h'
  naturality_comp {s t r} f g := by
    have hθrefl : ∀ {T' : Scheme.{u}}
        (x : (schemeStack U).toSchPseudofunctor.obj (.mk (op T'))),
        (θ (Iso.refl ((a.app (.mk (op T'))).toFunctor.obj x))).hom =
          𝟙 ((ψ.app (.mk (op T'))).toFunctor.obj x) := by
      intro T' x
      have h := congrArg Iso.hom (hθcoc (Iso.refl ((a.app (.mk (op T'))).toFunctor.obj x))
        (Iso.refl ((a.app (.mk (op T'))).toFunctor.obj x)))
      simp only [Iso.refl_trans, Iso.trans_hom, Category.comp_id] at h
      apply (cancel_epi (θ (Iso.refl ((a.app (.mk (op T'))).toFunctor.obj x))).hom).mp
      rw [Category.comp_id]
      exact h.symm
    have hθφ : ∀ {T' : Scheme.{u}}
        {x y : (schemeStack U).toSchPseudofunctor.obj (.mk (op T'))} (φ : x ⟶ y),
        (θ (asIso ((a.app (.mk (op T'))).toFunctor.map φ))).hom =
          (ψ.app (.mk (op T'))).toFunctor.map φ := by
      intro T' x y φ
      haveI : CategoryTheory.IsDiscrete
          ((schemeStack U).toSchPseudofunctor.obj (.mk (op T'))) :=
        CategoryTheory.Pseudofunctor.isDiscrete_ofPresheaf_obj _ _
      obtain rfl := IsDiscrete.eq_of_hom φ
      obtain rfl : φ = 𝟙 _ := Subsingleton.elim _ _
      simp only [CategoryTheory.Functor.map_id]
      have h1 : asIso (𝟙 ((a.app (.mk (op T'))).toFunctor.obj x)) = Iso.refl _ := by
        ext
        rfl
      rw [h1]
      exact hθrefl x
    ext x
    have h' : (ψ.naturality (f ≫ g)).hom.toNatTrans.app x ≫
        (X.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app
          ((ψ.app (.mk (op s.as.unop))).toFunctor.obj x) =
      (ψ.app (.mk (op r.as.unop))).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp f g).hom.toNatTrans.app x) ≫
        𝟙 _ ≫
        (ψ.naturality g).hom.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj x) ≫
        𝟙 _ ≫
        (X.toSchPseudofunctor.map g).toFunctor.map ((ψ.naturality f).hom.toNatTrans.app x) ≫
        𝟙 _ :=
      congrArg (fun α => α.toNatTrans.app x) (ψ.naturality_comp f g)
    show (ψ.naturality (f ≫ g)).hom.toNatTrans.app x ≫
        (X.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app
          ((ψ.app (.mk (op s.as.unop))).toFunctor.obj x) =
      (θ (asIso ((a.app (.mk (op r.as.unop))).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp f g).hom.toNatTrans.app x)))).hom ≫
        𝟙 _ ≫
        (ψ.naturality g).hom.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj x) ≫
        𝟙 _ ≫
        (X.toSchPseudofunctor.map g).toFunctor.map ((ψ.naturality f).hom.toNatTrans.app x) ≫
        𝟙 _
    rw [hθφ]
    exact h'

/-- The strong transformation from the stack of `U` to the induced pseudofunctor of
`a`: over a scheme `T` it is the functor sending a point of `U` over `T` to itself and a
morphism to the corresponding morphism in the induced category, that is the image of the
morphism under `a`; its naturality isomorphisms are identities. -/
private noncomputable def iTrans {F : StackInGroupoids.{u}} {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) F) :
    (schemeStack U).toSchPseudofunctor.StrongTrans (inducedPf a) where
  app T := ({
    obj := fun x => x
    map := fun {x y} φ => InducedCategory.homMk ((a.app T).toFunctor.map φ)
    map_id := by
      intro x
      apply InducedCategory.hom_ext
      show (a.app T).toFunctor.map (𝟙 x) = 𝟙 ((a.app T).toFunctor.obj x)
      simp only [CategoryTheory.Functor.map_id]
    map_comp := by
      intro x y z φ ψ'
      apply InducedCategory.hom_ext
      show (a.app T).toFunctor.map (φ ≫ ψ') =
        (a.app T).toFunctor.map φ ≫ (a.app T).toFunctor.map ψ'
      simp only [CategoryTheory.Functor.map_comp] } :
    ((schemeStack U).toSchPseudofunctor.obj T).α ⥤ ((inducedPf a).obj T).α).toCatHom
  naturality {s t} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun _ => Iso.refl _)
    (by
      intro x y φ
      apply InducedCategory.hom_ext
      show (a.app t).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.map f).toFunctor.map φ) ≫ 𝟙 _ =
        𝟙 _ ≫ ((a.naturality f).hom.toNatTrans.app x ≫
          (F.toSchPseudofunctor.map f).toFunctor.map ((a.app s).toFunctor.map φ) ≫
          (a.naturality f).inv.toNatTrans.app y)
      simp only [Category.comp_id, Category.id_comp]
      have hnat : (a.app t).toFunctor.map
            (((schemeStack U).toSchPseudofunctor.map f).toFunctor.map φ) ≫
            (a.naturality f).hom.toNatTrans.app y =
          (a.naturality f).hom.toNatTrans.app x ≫
          (F.toSchPseudofunctor.map f).toFunctor.map ((a.app s).toFunctor.map φ) :=
        (Cat.Hom.toNatIso (a.naturality f)).hom.naturality φ
      have hinv : (a.naturality f).hom.toNatTrans.app y ≫
          (a.naturality f).inv.toNatTrans.app y = 𝟙 _ := by
        have h := (Cat.Hom.toNatIso (a.naturality f)).hom_inv_id_app y
        simpa only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv] using h
      calc (a.app t).toFunctor.map
            (((schemeStack U).toSchPseudofunctor.map f).toFunctor.map φ)
          = (a.app t).toFunctor.map
              (((schemeStack U).toSchPseudofunctor.map f).toFunctor.map φ) ≫
              ((a.naturality f).hom.toNatTrans.app y ≫
                (a.naturality f).inv.toNatTrans.app y) := by
            rw [hinv]
            exact (Category.comp_id _).symm
        _ = ((a.app t).toFunctor.map
              (((schemeStack U).toSchPseudofunctor.map f).toFunctor.map φ) ≫
              (a.naturality f).hom.toNatTrans.app y) ≫
              (a.naturality f).inv.toNatTrans.app y := by
            simp only [Category.assoc]
        _ = ((a.naturality f).hom.toNatTrans.app x ≫
              (F.toSchPseudofunctor.map f).toFunctor.map ((a.app s).toFunctor.map φ)) ≫
              (a.naturality f).inv.toNatTrans.app y := by
            rw [hnat]
        _ = (a.naturality f).hom.toNatTrans.app x ≫
              (F.toSchPseudofunctor.map f).toFunctor.map ((a.app s).toFunctor.map φ) ≫
              (a.naturality f).inv.toNatTrans.app y := by
            simp only [Category.assoc]))
  naturality_naturality {s t} {f g} η := by
    have hη := LocallyDiscrete.eq_of_hom η
    subst hη
    have hηid : η = 𝟙 f := Subsingleton.elim _ _
    subst hηid
    ext x
    simp only [Cat.Hom₂.comp_app, PrelaxFunctor.map₂_id]
    erw [Cat.whiskerRight_app, Cat.whiskerLeft_app, Cat.Hom₂.id_app, Cat.Hom₂.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
  naturality_id T := by
    ext x
    apply InducedCategory.hom_ext
    show 𝟙 _ ≫ (a.app T).toFunctor.map
        (((schemeStack U).toSchPseudofunctor.mapId T).hom.toNatTrans.app x) =
      (a.app T).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapId T).hom.toNatTrans.app x) ≫
        𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  naturality_comp {s t r} f g := by
    ext x
    apply InducedCategory.hom_ext
    have hinv : (a.naturality g).hom.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj x) ≫
        (a.naturality g).inv.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj x) = 𝟙 _ := by
      have h := (Cat.Hom.toNatIso (a.naturality g)).hom_inv_id_app
        (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj x)
      simpa only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv] using h
    have hconj : (a.naturality g).hom.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj x) ≫
        (F.toSchPseudofunctor.map g).toFunctor.map (𝟙 _) ≫
        (a.naturality g).inv.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj x) = 𝟙 _ := by
      simp only [CategoryTheory.Functor.map_id]
      erw [Category.id_comp]
      exact hinv
    show 𝟙 _ ≫ (a.app r).toFunctor.map
        (((schemeStack U).toSchPseudofunctor.mapComp f g).hom.toNatTrans.app x) =
      (a.app r).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp f g).hom.toNatTrans.app x) ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
        ((a.naturality g).hom.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj x) ≫
        (F.toSchPseudofunctor.map g).toFunctor.map (𝟙 _) ≫
        (a.naturality g).inv.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj x)) ≫
        𝟙 _
    rw [hconj]
    simp only [Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm

/-- The inclusion `jTrans a` of the induced pseudofunctor of `a` into `F` is locally
full and locally faithful for the fppf topology (its components are induced functors,
hence fully faithful), and, under the local-lifts hypothesis `hlift`, locally
essentially surjective: an object of `F` over `T` lifts to `U` after the flat locally
finitely presented surjective base change supplied by `hlift`, whose singleton sieve
is a covering sieve, and every arrow of that sieve factors through the base change. -/
private theorem jTrans_isLocally {F : StackInGroupoids.{u}} {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) F)
    (hlift : ∀ {T : Scheme.{u}} (w : F.toSchPseudofunctor.obj (.mk (op T))),
      ∃ (V : Scheme.{u}) (e : V ⟶ T) (s : V ⟶ U),
        Flat e ∧ LocallyOfFinitePresentation e ∧ Surjective e ∧
        Nonempty ((a.app (.mk (op V))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨s⟩⟩) ≅
          (F.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj w)) :
    (jTrans a).IsLocallyFull Scheme.fppfTopology ∧
      (jTrans a).IsLocallyFaithful Scheme.fppfTopology ∧
      (jTrans a).IsLocallyEssSurj Scheme.fppfTopology := by
  haveI : ∀ b, ((jTrans a).app b).toFunctor.Full := fun b =>
    (fullyFaithfulInducedFunctor (fun x => (a.app b).toFunctor.obj x)).full
  haveI : ∀ b, ((jTrans a).app b).toFunctor.Faithful := fun b =>
    (fullyFaithfulInducedFunctor (fun x => (a.app b).toFunctor.obj x)).faithful
  refine ⟨inferInstance, inferInstance, ⟨fun {T} y => ?_⟩⟩
  obtain ⟨V₀, e, s, hflat, hlfp, hsurj, ⟨iso0⟩⟩ := hlift y
  haveI := hflat
  haveI := hlfp
  haveI := hsurj
  have hR : Sieve.ofArrows (fun _ : PUnit.{u + 1} => V₀) (fun _ => e) ∈
      Scheme.fppfTopology T := by
    show Sieve.generate (Presieve.ofArrows (fun _ : PUnit.{u + 1} => V₀)
      (fun _ => e)) ∈ Scheme.fppfTopology T
    rw [Presieve.ofArrows_pUnit]
    exact Precoverage.generate_mem_toGrothendieck
      (Scheme.Hom.singleton_mem_fppfPrecoverage e)
  refine ⟨Sieve.ofArrows (fun _ : PUnit.{u + 1} => V₀) (fun _ => e), hR, ?_⟩
  intro V f hf
  obtain ⟨_, g, rfl⟩ := (Sieve.mem_ofArrows_iff (fun _ : PUnit.{u + 1} => V₀)
    (fun _ => e) f).mp hf
  let x₀ : (schemeStack U).toSchPseudofunctor.obj (.mk (op V₀)) :=
    show ULift.{u + 1} (Discrete (V₀ ⟶ U)) from ⟨⟨s⟩⟩
  let x : (inducedPf a).obj (.mk (op V)) :=
    ((schemeStack U).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x₀
  refine ⟨x, ⟨?_⟩⟩
  show (a.app (.mk (op V))).toFunctor.obj x ≅
    (F.toSchPseudofunctor.map (g ≫ e).op.toLoc).toFunctor.obj y
  exact ((Cat.Hom.toNatIso (a.naturality g.op.toLoc)).app x₀) ≪≫
    (F.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso iso0 ≪≫
    ((Cat.Hom.toNatIso (F.toSchPseudofunctor.mapComp e.op.toLoc
      g.op.toLoc)).app y).symm

/-- Descent along local lifts (step of `finiteInertia_sliceQuotientMapDescent`; the
local-lifts adaptation of atlas descent `stack_morphism_descent`, with no base scheme
and no algebraicity hypothesis on the target): let `F` and `X` be stacks in groupoids on all schemes of
universe `u`, let `U` be a scheme of universe `u`, let `a : h_U ⟶ F` and `ψ : h_U ⟶ X`.
Suppose every object of `F` over a scheme `T` lifts to `U` after a flat, locally
finitely presented surjective base change `V ⟶ T`, with an isomorphism in `F` over `V`
between the image of the lift and the pullback of the object. Suppose given, for every
scheme `T` and two points of `U` over `T` whose images in `F` are isomorphic, an
isomorphism of their images under `ψ` in `X`, natural in `T` and satisfying the cocycle
condition on triples. Then there is a morphism `f0 : F ⟶ X` and an invertible
modification `η` from the composite of `a` with `f0` to `ψ`, whose components are
isomorphisms, and which carries the image under `f0` of an isomorphism between images
of points of `U` to the given identification `θ` of that isomorphism. -/
@[blueprint "descent_along_local_lifts"]
theorem descentAlongLocalLifts {F X : StackInGroupoids.{u}} {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) F)
    (ψ : StackInGroupoids.Hom (schemeStack U) X)
    (hlift : ∀ {T : Scheme.{u}} (w : F.toSchPseudofunctor.obj (.mk (op T))),
      ∃ (V : Scheme.{u}) (e : V ⟶ T) (s : V ⟶ U),
        Flat e ∧ LocallyOfFinitePresentation e ∧ Surjective e ∧
        Nonempty ((a.app (.mk (op V))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨s⟩⟩) ≅
          (F.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj w))
    (θ : ∀ {T : Scheme.{u}}
      {a₁ b₁ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))},
      ((a.app (.mk (op T))).toFunctor.obj a₁ ≅
        (a.app (.mk (op T))).toFunctor.obj b₁) →
      ((ψ.app (.mk (op T))).toFunctor.obj a₁ ≅
        (ψ.app (.mk (op T))).toFunctor.obj b₁))
    (hθnat : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {a₁ b₁ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (a.app (.mk (op T))).toFunctor.obj a₁ ≅
        (a.app (.mk (op T))).toFunctor.obj b₁),
      ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a₁).hom ≫
        ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ e).hom) =
      (θ ((Cat.Hom.toNatIso (a.naturality f.op.toLoc)).app a₁ ≪≫
        ((F.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
        ((Cat.Hom.toNatIso (a.naturality f.op.toLoc)).app b₁).symm)).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b₁).hom)
    (hθcoc : ∀ {T : Scheme.{u}}
      {a₁ b₁ c₁ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))}
      (e₁ : (a.app (.mk (op T))).toFunctor.obj a₁ ≅
        (a.app (.mk (op T))).toFunctor.obj b₁)
      (e₂ : (a.app (.mk (op T))).toFunctor.obj b₁ ≅
        (a.app (.mk (op T))).toFunctor.obj c₁),
      θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂) :
    ∃ f0 : StackInGroupoids.Hom F X,
      ∃ η : Pseudofunctor.StrongTrans.Modification (a.vcomp f0) ψ,
        (∀ (T : Scheme.{u})
          (a₁ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))),
          IsIso ((η.app (.mk (op T))).toNatTrans.app a₁)) ∧
        ∀ {T : Scheme.{u}}
          {a₁ b₁ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))}
          (e : (a.app (.mk (op T))).toFunctor.obj a₁ ≅
            (a.app (.mk (op T))).toFunctor.obj b₁),
          ((f0.app (.mk (op T))).toFunctor.mapIso e).hom ≫
            (η.app (.mk (op T))).toNatTrans.app b₁ =
          (η.app (.mk (op T))).toNatTrans.app a₁ ≫ (θ e).hom := by
  obtain ⟨hfull, hfaith, hess⟩ := jTrans_isLocally a hlift
  haveI := hfull
  haveI := hfaith
  haveI := hess
  have hsmall : ∀ ⦃U : Scheme.{u}⦄ (R : Sieve U), R ∈ Scheme.fppfTopology U →
      ∃ (ι : Type u) (X : ι → Scheme.{u}) (f : ∀ i, X i ⟶ U),
        Sieve.ofArrows X f ∈ Scheme.fppfTopology U ∧ Sieve.ofArrows X f ≤ R := by
    intro U R hR
    obtain ⟨ι, Y, f, hf⟩ :=
      GrothendieckTopology.HasCofinalSmallCovers.exists_ofArrows_mem.{u}
        (J := Scheme.fppfTopology) U
    refine ⟨{i // R (f i)}, fun i => Y i, fun i => f i, hf R hR, ?_⟩
    intro W g hg
    obtain ⟨i, s, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ g).mp hg
    exact R.downward_closed i.2 s
  let e := TauCeti.Stack.stackificationOfPseudofunctorEquivalence.{u, 0, 0}
    Scheme.fppfTopology hsmall (jTrans a)
  let t : (inducedPf a) ⟶ X.toSchPseudofunctor := tTrans a ψ θ hθnat hθcoc
  let lift := TauCeti.Stack.stackificationOfPseudofunctorLift.{u, 0, 0}
    Scheme.fppfTopology t
  let f0 : StackInGroupoids.Hom F X := e.inv ≫ lift
  let unit := TauCeti.Stack.toStackificationOfPseudofunctor.{u, 0, 0}
    Scheme.fppfTopology (inducedPf a)
  have eJ : unit ≫ e.hom ≅ jTrans a :=
    TauCeti.Stack.toStackificationOfPseudofunctorCompEquivalenceIso.{u, 0, 0}
      Scheme.fppfTopology hsmall (jTrans a)
  have eT : unit ≫ lift ≅ t :=
    TauCeti.Stack.toStackificationOfPseudofunctorCompLiftIso.{u, 0, 0}
      Scheme.fppfTopology t
  have μ : (jTrans a) ≫ f0 ≅ t := by
    calc (jTrans a) ≫ f0 ≅ ((jTrans a) ≫ e.inv) ≫ lift := (α_ _ _ _).symm
      _ ≅ ((unit ≫ e.hom) ≫ e.inv) ≫ lift :=
          Bicategory.whiskerRightIso (Bicategory.whiskerRightIso eJ.symm _) _
      _ ≅ (unit ≫ (e.hom ≫ e.inv)) ≫ lift := Bicategory.whiskerRightIso (α_ _ _ _) _
      _ ≅ (unit ≫ 𝟙 _) ≫ lift :=
          Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso unit e.unit.symm) _
      _ ≅ unit ≫ lift := Bicategory.whiskerRightIso (ρ_ unit) _
      _ ≅ t := eT
  have hi : ∀ {s t : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : s ⟶ t)
      (x : (schemeStack U).toSchPseudofunctor.obj s),
      ((iTrans a).naturality f).hom.toNatTrans.app x = 𝟙 _ := fun f x => rfl
  have hj : ∀ {s t : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : s ⟶ t)
      (y : (inducedPf a).obj s),
      ((jTrans a).naturality f).hom.toNatTrans.app y =
        (a.naturality f).hom.toNatTrans.app y := fun f y => rfl
  have ht : ∀ {s t : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : s ⟶ t)
      (y : (inducedPf a).obj s),
      (((tTrans a ψ θ hθnat hθcoc).naturality f).hom.toNatTrans.app y) =
        (ψ.naturality f).hom.toNatTrans.app y := fun f y => rfl
  have happ_a : ∀ V, ((iTrans a).vcomp (jTrans a)).app V = a.app V :=
    fun V => rfl
  have hnat_a : ∀ {s t : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : s ⟶ t)
      (x : (schemeStack U).toSchPseudofunctor.obj s),
      (((iTrans a).vcomp (jTrans a)).naturality f).hom.toNatTrans.app x =
        (a.naturality f).hom.toNatTrans.app x := by
    intro s t f x
    have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (iTrans a) (jTrans a) f x
    have step2 : ((jTrans a).app t).toFunctor.map
          (((iTrans a).naturality f).hom.toNatTrans.app x) ≫
          ((jTrans a).naturality f).hom.toNatTrans.app
            (((iTrans a).app s).toFunctor.obj x) =
        (a.naturality f).hom.toNatTrans.app x := by
      rw [hi f x, hj f]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    exact hcomp.trans step2
  have hθrefl : ∀ {T' : Scheme.{u}}
      (x : (schemeStack U).toSchPseudofunctor.obj (.mk (op T'))),
      (θ (Iso.refl ((a.app (.mk (op T'))).toFunctor.obj x))).hom =
        𝟙 ((ψ.app (.mk (op T'))).toFunctor.obj x) := by
    intro T' x
    have h := congrArg Iso.hom (hθcoc (Iso.refl ((a.app (.mk (op T'))).toFunctor.obj x))
      (Iso.refl ((a.app (.mk (op T'))).toFunctor.obj x)))
    simp only [Iso.refl_trans, Iso.trans_hom, Category.comp_id] at h
    apply (cancel_epi (θ (Iso.refl ((a.app (.mk (op T'))).toFunctor.obj x))).hom).mp
    rw [Category.comp_id]
    exact h.symm
  have hθφ : ∀ {T' : Scheme.{u}}
      {x y : (schemeStack U).toSchPseudofunctor.obj (.mk (op T'))} (φ : x ⟶ y),
      (θ (asIso ((a.app (.mk (op T'))).toFunctor.map φ))).hom =
        (ψ.app (.mk (op T'))).toFunctor.map φ := by
    intro T' x y φ
    haveI : CategoryTheory.IsDiscrete
        ((schemeStack U).toSchPseudofunctor.obj (.mk (op T'))) :=
      CategoryTheory.Pseudofunctor.isDiscrete_ofPresheaf_obj _ _
    obtain rfl := IsDiscrete.eq_of_hom φ
    obtain rfl : φ = 𝟙 _ := Subsingleton.elim _ _
    simp only [CategoryTheory.Functor.map_id]
    have h1 : asIso (𝟙 ((a.app (.mk (op T'))).toFunctor.obj x)) = Iso.refl _ := by
      ext
      rfl
    rw [h1]
    exact hθrefl x
  have happ_t : ∀ V, ((iTrans a).vcomp t).app V = ψ.app V := by
    intro V
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro x
      rfl
    · intro x y φ
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact hθφ φ
  have hnat_t : ∀ {s t₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : s ⟶ t₂)
      (x : (schemeStack U).toSchPseudofunctor.obj s),
      (((iTrans a).vcomp t).naturality f).hom.toNatTrans.app x =
        (ψ.naturality f).hom.toNatTrans.app x := by
    intro s t₂ f x
    have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (iTrans a) t f x
    have step2 : (t.app t₂).toFunctor.map
          (((iTrans a).naturality f).hom.toNatTrans.app x) ≫
          (t.naturality f).hom.toNatTrans.app
            (((iTrans a).app s).toFunctor.obj x) =
        (ψ.naturality f).hom.toNatTrans.app x := by
      rw [hi f x, ht f]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    exact hcomp.trans step2
  let eaIso : ((iTrans a) ≫ (jTrans a)) ≅ a :=
    Pseudofunctor.StrongTrans.isoMk (fun T => eqToIso (happ_a T)) (by
      intro s t f
      ext x
      have e1 : (eqToIso (happ_a t)).hom.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj x) = 𝟙 _ := rfl
      have e2 : (eqToIso (happ_a s)).hom.toNatTrans.app x = 𝟙 _ := rfl
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, e1, e2]
      erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
      exact (hnat_a f x).symm)
  let etApp : ∀ T, (((iTrans a) ≫ t).app T) ≅ (ψ.app T) :=
    fun T => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y φ
      show (θ (asIso ((a.app _).toFunctor.map φ))).hom ≫ 𝟙 _ =
        𝟙 _ ≫ (ψ.app _).toFunctor.map φ
      rw [hθφ φ]
      simp))
  let etIso : ((iTrans a) ≫ t) ≅ ψ :=
    Pseudofunctor.StrongTrans.isoMk etApp (by
      intro s t₂ f
      ext x
      have e1 : (etApp t₂).hom.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj x) = 𝟙 _ := rfl
      have e2 : (etApp s).hom.toNatTrans.app x = 𝟙 _ := rfl
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, e1, e2]
      erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
      exact (hnat_t f x).symm)
  let testStitch (W X Y Z : SchPseudofunctor.{u})
      (i : W ⟶ X) (j : X ⟶ Y) (a : W ⟶ Y)
      (f : Y ⟶ Z) (t : X ⟶ Z) (ψ : W ⟶ Z)
      (ea : i ≫ j ≅ a) (μ : j ≫ f ≅ t) (et : i ≫ t ≅ ψ) :
      a ≫ f ≅ ψ :=
    Bicategory.whiskerRightIso ea.symm f ≪≫ (α_ i j f) ≪≫
    Bicategory.whiskerLeftIso i μ ≪≫ et
  let ηiso := testStitch (schemeStack U).toSchPseudofunctor (inducedPf a)
    F.toSchPseudofunctor X.toSchPseudofunctor (iTrans a) (jTrans a) a f0 t ψ eaIso μ etIso
  have eta_app : ∀ (T : Scheme.{u}) (x : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))),
      (ηiso.hom.as.app (.mk (op T))).toNatTrans.app x =
        (μ.hom.as.app (.mk (op T))).toNatTrans.app
          (((iTrans a).app (.mk (op T))).toFunctor.obj x) := by
    intro T x
    let m := (μ.hom.as.app (.mk (op T))).toNatTrans.app
          (((iTrans a).app (.mk (op T))).toFunctor.obj x)
    change ((f0.app (.mk (op T))).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ m ≫ 𝟙 _) = m
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    exact Category.comp_id m
  refine ⟨f0, ηiso.hom.as, ?_, ?_⟩
  · intro T x
    infer_instance
  · intro T x y e
    rw [eta_app, eta_app]
    let g : ((iTrans a).app (.mk (op T))).toFunctor.obj x ⟶
        ((iTrans a).app (.mk (op T))).toFunctor.obj y := InducedCategory.homMk e.hom
    have hh := (μ.hom.as.app (.mk (op T))).toNatTrans.naturality g
    have he : e = asIso e.hom := by ext; rfl
    conv_rhs => rw [he]
    exact hh

end HodgeAtoms.Stack
