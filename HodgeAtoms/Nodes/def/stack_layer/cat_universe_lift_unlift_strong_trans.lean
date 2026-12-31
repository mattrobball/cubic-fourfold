module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans_functor
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift

/-!
# The unlift of a strong transformation along the universe lift of hom types

For pseudofunctors `F G : B ⥤ᵖ Cat.{v, u}` from any bicategory `B`, a strong transformation
`η : F.comp catULift.{w} ⟶ G.comp catULift.{w}` gives the strong transformation
`unliftStrongTrans η : F ⟶ G` with components `unliftCatFunctor (η.app a).toFunctor` and
naturality isomorphisms `unliftStrongTransNaturality η f` whose components are the downs of the
components of the naturality isomorphism of `η`.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u w₁ v₁ u₁

/-- The component functor of `unliftStrongTrans` at an object `a`, before packaging as a
`Cat` 1-morphism. -/
def unliftStrongTransAppFunctor {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F.comp catULift.{w} ⟶ G.comp catULift.{w}) (a : B) :
    F.obj a ⥤ G.obj a :=
  unliftCatFunctor (η.app a).toFunctor

/-- The unlifted naturality isomorphism at `f : a ⟶ b`. Its component at `x` is the down of
the component of the lifted naturality isomorphism at `x`. -/
def unliftStrongTransNaturality {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F.comp catULift.{w} ⟶ G.comp catULift.{w})
    {a b : B} (f : a ⟶ b) :
    (F.map f).toFunctor ⋙ unliftStrongTransAppFunctor η b ≅
      unliftStrongTransAppFunctor η a ⋙ (G.map f).toFunctor :=
  let ν := Cat.Hom.toNatIso (η.naturality f)
  NatIso.ofComponents
    (fun x => Iso.mk (ν.app x).hom.down (ν.app x).inv.down
      (congrArg ULift.down (ν.app x).hom_inv_id)
      (congrArg ULift.down (ν.app x).inv_hom_id))
    (fun {x y} g => by
      have h := NatTrans.naturality ν.hom (ULift.up g)
      exact congrArg ULift.down h)

/-- The component at `x` of the unlifted naturality isomorphism is the down of the component of
the lifted naturality isomorphism. -/
lemma unliftStrongTransNaturality_hom_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F.comp catULift.{w} ⟶ G.comp catULift.{w})
    {a b : B} (f : a ⟶ b) (x : F.obj a) :
    (unliftStrongTransNaturality η f).hom.app x = ((η.naturality f).hom.toNatTrans.app x).down :=
  rfl

/-- The component at `x` of the inverse of the unlifted naturality isomorphism is the down of
the component of the inverse of the lifted naturality isomorphism. -/
lemma unliftStrongTransNaturality_inv_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F.comp catULift.{w} ⟶ G.comp catULift.{w})
    {a b : B} (f : a ⟶ b) (x : F.obj a) :
    (unliftStrongTransNaturality η f).inv.app x = ((η.naturality f).inv.toNatTrans.app x).down :=
  rfl

/-- The components `unliftStrongTransAppFunctor η a` and naturality isomorphisms
`unliftStrongTransNaturality η f` of a strong transformation `η : F.comp catULift ⟶ G.comp
catULift` satisfy the three laws of a strong transformation `F ⟶ G`, with the naturality
isomorphisms packaged as `Cat` 2-isomorphisms. -/
theorem unliftStrongTrans_laws {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F.comp catULift.{w} ⟶ G.comp catULift.{w}) :
    (∀ {a b : B} {f g : a ⟶ b} (θ : f ⟶ g),
      F.map₂ θ ▷ (unliftStrongTransAppFunctor η b).toCatHom ≫
          (Cat.Hom.isoMk (unliftStrongTransNaturality η g)).hom =
        (Cat.Hom.isoMk (unliftStrongTransNaturality η f)).hom ≫
          (unliftStrongTransAppFunctor η a).toCatHom ◁ G.map₂ θ) ∧
    (∀ a : B,
      (Cat.Hom.isoMk (unliftStrongTransNaturality η (𝟙 a))).hom ≫
          (unliftStrongTransAppFunctor η a).toCatHom ◁ (G.mapId a).hom =
        (F.mapId a).hom ▷ (unliftStrongTransAppFunctor η a).toCatHom ≫
          (λ_ (unliftStrongTransAppFunctor η a).toCatHom).hom ≫
            (ρ_ (unliftStrongTransAppFunctor η a).toCatHom).inv) ∧
    (∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      (Cat.Hom.isoMk (unliftStrongTransNaturality η (f ≫ g))).hom ≫
          (unliftStrongTransAppFunctor η a).toCatHom ◁ (G.mapComp f g).hom =
        (F.mapComp f g).hom ▷ (unliftStrongTransAppFunctor η c).toCatHom ≫ (α_ _ _ _).hom ≫
          F.map f ◁ (Cat.Hom.isoMk (unliftStrongTransNaturality η g)).hom ≫ (α_ _ _ _).inv ≫
            (Cat.Hom.isoMk (unliftStrongTransNaturality η f)).hom ▷ G.map g ≫ (α_ _ _ _).hom) := by
  set_option backward.isDefEq.respectTransparency false in
    refine ⟨?_, ?_, ?_⟩
    · intro a b f g θ
      ext x
      have h := congrArg (fun τ => τ.toNatTrans.app x) (η.naturality_naturality θ)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h ⊢
      simp (config := { instances := true }) [catULift, Pseudofunctor.comp, PrelaxFunctor.comp,
        PrelaxFunctorStruct.comp, Prefunctor.comp, StrictPseudofunctor.mk'', ULiftHom.up,
        ULiftHom.down, ULiftHom.objUp, ULiftHom.objDown, ULiftHom.category, Cat.str, Cat.of,
        unliftStrongTransAppFunctor, unliftCatFunctor] at h ⊢
      simp only [unliftStrongTransNaturality_hom_app]
      exact congrArg ULift.down h
    · intro a
      ext x
      have h := congrArg (fun τ => τ.toNatTrans.app x) (η.naturality_id a)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app] at h ⊢
      simp (config := { instances := true }) [catULift, Pseudofunctor.comp, PrelaxFunctor.comp,
        PrelaxFunctorStruct.comp, Prefunctor.comp, StrictPseudofunctor.mk'', ULiftHom.up,
        ULiftHom.down, ULiftHom.objUp, ULiftHom.objDown, ULiftHom.category, Cat.str, Cat.of,
        unliftStrongTransAppFunctor, unliftCatFunctor] at h ⊢
      simp only [unliftStrongTransNaturality_hom_app]
      exact congrArg ULift.down h
    · intro a b c f g
      ext x
      have h := congrArg (fun τ => τ.toNatTrans.app x) (η.naturality_comp f g)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app] at h ⊢
      simp (config := { instances := true }) [catULift, Pseudofunctor.comp, PrelaxFunctor.comp,
        PrelaxFunctorStruct.comp, Prefunctor.comp, StrictPseudofunctor.mk'', ULiftHom.up,
        ULiftHom.down, ULiftHom.objUp, ULiftHom.objDown, ULiftHom.category, Cat.str, Cat.of,
        unliftStrongTransAppFunctor, unliftCatFunctor] at h ⊢
      simp only [unliftStrongTransNaturality_hom_app]
      exact congrArg ULift.down h

/-- A strong transformation between pseudofunctors whiskered with the universe lift `catULift`
unlifts to a strong transformation between the original pseudofunctors, with component at `a`
the downing of the component of `η`. -/
@[blueprint "def.stack_layer.cat_universe_lift_unlift_strong_trans"]
def unliftStrongTrans {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F.comp catULift.{w} ⟶ G.comp catULift.{w}) : F ⟶ G where
  app a := (unliftStrongTransAppFunctor η a).toCatHom
  naturality {_a _b} f := Cat.Hom.isoMk (unliftStrongTransNaturality η f)
  naturality_naturality {a b} {f g : a ⟶ b} (θ : f ⟶ g) := (unliftStrongTrans_laws η).1 θ
  naturality_id (a : B) := (unliftStrongTrans_laws η).2.1 a
  naturality_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) := (unliftStrongTrans_laws η).2.2 f g

/-- The component at `x` of the `Cat` 2-isomorphism witnessing the naturality of
`unliftStrongTrans η` is the down of the component of the lifted naturality isomorphism. -/
lemma unliftStrongTrans_naturality_hom_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F.comp catULift.{w} ⟶ G.comp catULift.{w})
    {a b : B} (f : a ⟶ b) (x : F.obj a) :
    ((unliftStrongTrans η).naturality f).hom.toNatTrans.app x =
      ((η.naturality f).hom.toNatTrans.app x).down :=
  rfl

/-- The component at `x` of the inverse of the `Cat` 2-isomorphism witnessing the naturality of
`unliftStrongTrans η` is the down of the component of the inverse of the lifted naturality
isomorphism. -/
lemma unliftStrongTrans_naturality_inv_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F.comp catULift.{w} ⟶ G.comp catULift.{w})
    {a b : B} (f : a ⟶ b) (x : F.obj a) :
    ((unliftStrongTrans η).naturality f).inv.toNatTrans.app x =
      ((η.naturality f).inv.toNatTrans.app x).down :=
  rfl

/-- The component of `unliftStrongTrans η` at `a`, on objects, is the component of `η`. -/
lemma unliftStrongTrans_app_obj {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F.comp catULift.{w} ⟶ G.comp catULift.{w}) (a : B)
    (x : F.obj a) :
    ((unliftStrongTrans η).app a).toFunctor.obj x = (η.app a).toFunctor.obj x :=
  rfl

/-- The component of `unliftStrongTrans η` at `a`, on morphisms, is the down of the
corresponding component of `η`. -/
lemma unliftStrongTrans_app_map {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F.comp catULift.{w} ⟶ G.comp catULift.{w}) (a : B)
    {x y : F.obj a} (f : x ⟶ y) :
    ((unliftStrongTrans η).app a).toFunctor.map f = ((η.app a).toFunctor.map (ULift.up f)).down :=
  rfl

/-- Vertical composition commutes with `unliftStrongTrans`. -/
theorem unliftStrongTrans_vcomp {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G H : B ⥤ᵖ Cat.{v, u}}
    (η : F.comp catULift.{w} ⟶ G.comp catULift.{w})
    (θ : G.comp catULift.{w} ⟶ H.comp catULift.{w}) :
    unliftStrongTrans (η ≫ θ) = unliftStrongTrans η ≫ unliftStrongTrans θ := by
  set_option backward.isDefEq.respectTransparency false in
    rfl

/-- The isomorphism between unlifts induced by an isomorphism between the lifted
strong transformations. -/
@[no_expose] def unliftStrongTransIso {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} {η θ : F.comp catULift.{w} ⟶ G.comp catULift.{w}} (i : η ≅ θ) :
    unliftStrongTrans η ≅ unliftStrongTrans θ :=
  Pseudofunctor.StrongTrans.isoMk
    (fun a =>
      let Hη : ULiftHom.{w} (F.obj a) ⥤ ULiftHom.{w} (G.obj a) := (η.app a).toFunctor
      let Hθ : ULiftHom.{w} (F.obj a) ⥤ ULiftHom.{w} (G.obj a) := (θ.app a).toFunctor
      let ν : Hη ≅ Hθ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp i a)
      let upF : (F.obj a) ⥤ ULiftHom.{w} (F.obj a) := ULiftHom.up
      let downG : ULiftHom.{w} (G.obj a) ⥤ (G.obj a) := ULiftHom.down
      Cat.Hom.isoMk (Functor.isoWhiskerRight (Functor.isoWhiskerLeft upF ν) downG))
    (fun {a b} f => by
      set_option backward.isDefEq.respectTransparency false in
      apply Cat.Hom₂.ext
      ext x
      have h := congrArg (fun τ => τ.toNatTrans.app x) (i.hom.as.naturality f)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
        Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
        Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] at h ⊢
      simp (config := { instances := true }) [catULift, Pseudofunctor.comp, PrelaxFunctor.comp,
        PrelaxFunctorStruct.comp, Prefunctor.comp, StrictPseudofunctor.mk'', ULiftHom.up,
        ULiftHom.down, ULiftHom.objUp, ULiftHom.objDown, ULiftHom.category, Cat.str, Cat.of,
        Functor.whiskerLeft, Functor.whiskerRight, Functor.comp_obj] at h ⊢
      rw [unliftStrongTrans_naturality_hom_app (η := θ) f x,
        unliftStrongTrans_naturality_hom_app (η := η) f x]
      exact congrArg ULift.down h)

/-- The component at `a` and `x` of `unliftStrongTransIso i` is the down of the component of `i`. -/
lemma unliftStrongTransIso_hom_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} {η θ : F.comp catULift.{w} ⟶ G.comp catULift.{w}} (i : η ≅ θ)
    (a : B) (x : F.obj a) :
    ((unliftStrongTransIso i).hom.as.app a).toNatTrans.app x =
      ((i.hom.as.app a).toNatTrans.app x).down := by
  set_option backward.isDefEq.respectTransparency false in
  simp [unliftStrongTransIso, Pseudofunctor.StrongTrans.isoMk, ULiftHom.objUp]

end HodgeAtoms.Stack
