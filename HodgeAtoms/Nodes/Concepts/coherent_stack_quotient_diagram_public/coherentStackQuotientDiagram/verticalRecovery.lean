module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp

public section
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe v u v₂ u₂ w w'

set_option backward.isDefEq.respectTransparency false in
/-- Recover the cocone modification from a vertical comparison after forgetting labels. -/
theorem coconeIso_of_vertical {C : Type u} [Category.{v} C] {D : Type w} [Category.{w'} D]
    (K : D ⥤ C) {P : LocallyDiscrete D ⥤ᵖ Cat.{v₂, u₂}}
    {Q : LocallyDiscrete C ⥤ᵖ Cat.{v₂, u₂}} (hQ : ∀ c, IsGroupoid (Q.obj ⟨c⟩))
    (a b : P ⟶ K.toPseudofunctor.comp Q)
    (η : Pseudofunctor.Grothendieck.map a ⋙ grothendieckPrecomp K Q ⟶
      Pseudofunctor.Grothendieck.map b ⋙ grothendieckPrecomp K Q)
    (hv : ∀ x, (η.app x).base = 𝟙 (K.obj x.base)) : Nonempty (a ≅ b) := by
  let j {s : C} {y z : Q.obj ⟨s⟩} (w : y ⟶ z) :
      (⟨s, y⟩ : Pseudofunctor.Grothendieck Q) ⟶ ⟨s, z⟩ :=
    { base := 𝟙 s
      fiber := (Q.mapId ⟨s⟩).hom.toNatTrans.app y ≫ w }
  have post : ∀ {X : Pseudofunctor.Grothendieck Q} {s : C} {y z : Q.obj ⟨s⟩}
      (f : X ⟶ ⟨s, y⟩) (w : y ⟶ z),
      f ≫ j w = { base := f.base, fiber := f.fiber ≫ w } := by
    intro X s y z f w
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.comp_id _) ?_
    simp [j, Q.mapComp_id_right_hom_app, Strict.rightUnitor_eqToIso,
      ← reassoc_of% Cat.Hom₂.comp_app, PrelaxFunctor.map₂_eqToHom]
  have pre : ∀ {Y : Pseudofunctor.Grothendieck Q} {s : C} {x y : Q.obj ⟨s⟩}
      (w : x ⟶ y) (f : (⟨s, y⟩ : Pseudofunctor.Grothendieck Q) ⟶ Y),
      j w ≫ f = { base := f.base, fiber := (Q.map f.base.toLoc).toFunctor.map w ≫ f.fiber } := by
    intro Y s x y w f
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.id_comp _) ?_
    change eqToHom _ ≫ ((Q.mapComp (𝟙 (⟨s⟩ : LocallyDiscrete C)) f.base.toLoc).hom.toNatTrans.app x ≫
      (Q.map f.base.toLoc).toFunctor.map ((Q.mapId ⟨s⟩).hom.toNatTrans.app x ≫ w) ≫ f.fiber) = _
    erw [Q.mapComp_id_left_hom_app, Category.assoc, ← Functor.map_comp_assoc,
      Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
    simp [Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.eqToHom_toNatTrans]
  have vert : ∀ {s : C} {y z : Q.obj ⟨s⟩}
      (f : (⟨s, y⟩ : Pseudofunctor.Grothendieck Q) ⟶ ⟨s, z⟩),
      f.base = 𝟙 s → ∃ v : y ⟶ z, f = j v := by
    rintro s y z ⟨k, f⟩ (hk : k = 𝟙 s)
    subst k
    refine ⟨(Q.mapId ⟨s⟩).inv.toNatTrans.app y ≫ f, ?_⟩
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    exact (Category.id_comp _).trans (Cat.Hom.hom_inv_id_toNatTrans_app_assoc _ _ _).symm
  have pick (x : P.Grothendieck) : ∃ w : (a.app ⟨x.base⟩).toFunctor.obj x.fiber ⟶
      (b.app ⟨x.base⟩).toFunctor.obj x.fiber, η.app x = j w := vert (η.app x) (hv x)
  choose m hm using pick
  have hgrp (s : D) : IsGroupoid ((K.toPseudofunctor.comp Q).obj ⟨s⟩) := hQ _
  have law (s t : D) (f : s ⟶ t) (x : P.obj ⟨s⟩) (y : P.obj ⟨t⟩)
      (g : (P.map f.toLoc).toFunctor.obj x ⟶ y) :
      ((a.naturality f.toLoc).inv.toNatTrans.app x ≫ (a.app ⟨t⟩).toFunctor.map g) ≫
        m ⟨t, y⟩ = (Q.map (K.map f).toLoc).toFunctor.map (m ⟨s, x⟩) ≫
        (b.naturality f.toLoc).inv.toNatTrans.app x ≫ (b.app ⟨t⟩).toFunctor.map g := by
    let l : (⟨s, x⟩ : P.Grothendieck) ⟶ ⟨t, y⟩ := ⟨f, g⟩
    have e := η.naturality l
    erw [hm, hm, post, pre] at e
    exact eq_of_heq (Pseudofunctor.Grothendieck.Hom.mk.inj e).2
  have basic (s t : D) (f : s ⟶ t) (x : P.obj ⟨s⟩) :
      (a.naturality f.toLoc).inv.toNatTrans.app x ≫ m ⟨t, (P.map f.toLoc).toFunctor.obj x⟩ =
      (Q.map (K.map f).toLoc).toFunctor.map (m ⟨s, x⟩) ≫
        (b.naturality f.toLoc).inv.toNatTrans.app x := by
    have e := law s t f x _ (𝟙 _)
    erw [Functor.map_id, Functor.map_id, Category.comp_id, Category.comp_id] at e
    exact e
  have nat (s : D) {x y : P.obj ⟨s⟩} (g : x ⟶ y) :
      (a.app ⟨s⟩).toFunctor.map g ≫ m ⟨s, y⟩ = m ⟨s, x⟩ ≫ (b.app ⟨s⟩).toFunctor.map g := by
    let i := (P.mapId ⟨s⟩).hom.toNatTrans.app x
    have e := law s s (𝟙 s) x y (i ≫ g)
    have h := law s s (𝟙 s) x x i
    have : IsGroupoid ((K.toPseudofunctor.comp Q).obj ⟨s⟩) := hgrp s
    apply (cancel_epi ((a.naturality (𝟙 s).toLoc).inv.toNatTrans.app x ≫
      (a.app ⟨s⟩).toFunctor.map i)).mp
    erw [← Category.assoc _ (m ⟨s, x⟩), h]
    erw [Functor.map_comp, Functor.map_comp] at e
    simpa only [Category.assoc] using e
  have invertible (z : P.Grothendieck) : IsIso (m z) := by
    have : IsGroupoid ((K.toPseudofunctor.comp Q).obj ⟨z.base⟩) := hgrp _
    infer_instance
  let jiso (s : LocallyDiscrete D) : a.app s ≅ b.app s :=
    Cat.Hom.isoMk (NatIso.ofComponents (F := (a.app s).toFunctor) (G := (b.app s).toFunctor)
      (fun x => asIso (m ⟨s.as, x⟩)) (fun g => nat s.as g))
  refine ⟨Pseudofunctor.StrongTrans.isoMk jiso ?_⟩
  intro s t f
  ext x
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
  rw [← cancel_epi ((a.naturality f).inv.toNatTrans.app x),
    ← cancel_mono ((b.naturality f).inv.toNatTrans.app x)]
  simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc,
    Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
  exact basic _ _ f.as x

end HodgeAtoms.Stack
