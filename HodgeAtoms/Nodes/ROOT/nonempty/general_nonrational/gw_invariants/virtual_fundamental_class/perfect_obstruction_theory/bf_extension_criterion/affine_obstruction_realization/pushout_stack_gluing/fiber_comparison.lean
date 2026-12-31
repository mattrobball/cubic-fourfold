module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u v w z

public section

variable {C : Type u} [Category.{v} C]
  {D E F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}}

set_option backward.isDefEq.respectTransparency false in
/-- Mapping a total arrow successively agrees on fibre components with mapping
it by the composite strong transformation. -/
theorem mapTotalFiber_comp (p : D ⟶ E) (q : E ⟶ F)
    {x y : D.CoGrothendieck} (f : x ⟶ y) :
    ((map (p ≫ q)).map f).fiber = ((map q).map ((map p).map f)).fiber := by
  simp only [map_map_fiber, 
    Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_map,
    Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom, Cat.Hom₂.comp_app,
    Functor.map_comp, Category.assoc]
  simp
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A modification commutes with the fibre components of mapped total arrows. -/
theorem mapTotalFiber_naturality {p q : D ⟶ E} (e : p ⟶ q)
    {x y : D.CoGrothendieck} (f : x ⟶ y) :
    (e.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫ ((map q).map f).fiber =
      ((map p).map f).fiber ≫ (E.map f.base.op.toLoc).toFunctor.map
        ((e.as.app ⟨op y.base⟩).toNatTrans.app y.fiber) := by
  have h := congrArg (fun a => Cat.Hom₂.toNatTrans a |>.app y.fiber)
    (e.as.naturality f.base.op.toLoc)
  simp only [map_map_fiber, Category.assoc]
  rw [← Category.assoc, ← NatTrans.naturality, Category.assoc]
  exact congrArg (fun t => (p.app ⟨op x.base⟩).toFunctor.map f.fiber ≫ t) h

/-- Mapping two arrows in a discrete fibre with the same endpoints and base
gives the same fibre arrow after transport of source and target. -/
theorem mapTotalFiber_transport (p : D ⟶ E) {X Y : C}
    (a a' : D.obj ⟨op X⟩) (b : D.obj ⟨op Y⟩)
    (sub : ∀ x y : D.obj ⟨op X⟩, Subsingleton (x ⟶ y))
    (f : (⟨X,a⟩ : D.CoGrothendieck) ⟶ ⟨Y,b⟩)
    (g : (⟨X,a'⟩ : D.CoGrothendieck) ⟶ ⟨Y,b⟩)
    (ha : a = a') (h : f.base = g.base) :
    ((map p).map f).fiber ≫ eqToHom (congrArg (fun k : X ⟶ Y =>
      (E.map k.op.toLoc).toFunctor.obj ((p.app ⟨op Y⟩).toFunctor.obj b)) h) =
    eqToHom (congrArg (p.app ⟨op X⟩).toFunctor.obj ha) ≫ ((map p).map g).fiber := by
  subst a'
  have he : f = g := Hom.ext f g h (@Subsingleton.elim _ (sub _ _) _ _)
  subst g
  exact (Category.comp_id ((map p).map f).fiber).trans (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Fibre components of a mapped composite, with the first leg already mapped
by another strong transformation. -/
theorem mapTotalFiber_paste (p : D ⟶ E) (q : E ⟶ F)
    {x y : D.CoGrothendieck} {t : E.CoGrothendieck}
    (f : x ⟶ y) (b : (map p).obj y ⟶ t) :
    ((map q).map ((map p).map f ≫ b)).fiber =
      ((map (p ≫ q)).map f).fiber ≫
        (F.map f.base.op.toLoc).toFunctor.map ((map q).map b).fiber ≫
        (F.mapComp b.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app
          ((q.app ⟨op t.base⟩).toFunctor.obj t.fiber) := by
  have w := Hom.congr ((map q).map_comp ((map p).map f) b)
  rw [mapTotalFiber_comp]
  rw [eqToHom_refl, Category.comp_id] at w
  exact w

open Bicategory

/-- At a test object, reassociating across an equality of composites is
transport along the corresponding equality of values. -/
theorem eval_whiskerRight_transport {K L : D ⟶ E} (h : K = L) (q : E ⟶ F)
    (X : LocallyDiscrete Cᵒᵖ) (x : D.obj X) :
    ((whiskerRightIso (eqToIso h) q).hom.as.app X).toNatTrans.app x =
      eqToHom (congrArg (fun k : D ⟶ E =>
        (q.app X).toFunctor.obj ((k.app X).toFunctor.obj x)) h) := by
  subst L
  change (q.app X).toFunctor.map (𝟙 _) = 𝟙 _
  exact CategoryTheory.Functor.map_id _ _

end
end HodgeAtoms.Stack
