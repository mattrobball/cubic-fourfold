module

public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.EssentiallySmall
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Evaluation of universe-lifted strong transformations after reassociation and left whiskering

Abstract helper lemmas for evaluating the component functors and forward naturality components of
`liftStrongTrans d ≫ eqToHom ha ≫ π.whiskerLeft W`, and for cancelling `ULiftHom.down` and
`ShrinkHoms.inverse` from an equality of functors.
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v v' u u' w₁ v₁ u₁ w₂ v₂ u₂

/-- Evaluating the component functor of a universe-lifted strong transformation composed with a
pseudofunctor reassociation `eqToHom` and a left-whiskered strong transformation. -/
theorem liftStrongTrans_comp_eqToHom_comp_whiskerLeft_app
    {K : Type u₁} [Bicategory.{w₁, v₁} K]
    {K' : Type u₂} [Bicategory.{w₂, v₂} K']
    (π : K' ⥤ᵖ K) {A : K' ⥤ᵖ Cat.{v, u}} {M : K ⥤ᵖ Cat.{v, u}} {N : K ⥤ᵖ Cat.{max v w, u}}
    (d : A ⟶ π.comp M)
    (ha : (π.comp M).comp catULift.{w} = π.comp (M.comp catULift.{w}))
    (W : M.comp catULift.{w} ⟶ N) (a : K') :
    ((liftStrongTrans.{w} d ≫ eqToHom ha ≫ π.whiskerLeft W).app a).toFunctor =
      (ULiftHom.down : ULiftHom.{w} (A.obj a) ⥤ A.obj a) ⋙ (d.app a).toFunctor ⋙
        (ULiftHom.up : M.obj (π.obj a) ⥤ ULiftHom.{w} (M.obj (π.obj a))) ⋙
        (W.app (π.obj a)).toFunctor := by
  have happ : ∀ {F G : K' ⥤ᵖ Cat.{max v w, u}} (α : A.comp catULift.{w} ⟶ F) (h : F = G)
      (β : G ⟶ π.comp N) (X : Cat.{max v w, u}) (hF : F.obj a = X)
      (α' : (A.comp catULift.{w}).obj a ⟶ X) (β' : X ⟶ (π.comp N).obj a),
      α.app a ≍ α' → β.app a ≍ β' →
      (α ≫ eqToHom h ≫ β).app a = α' ≫ β' := by
    intro F G α h β X hF α' β' hα hβ
    subst h hF
    obtain rfl : α.app a = α' := eq_of_heq hα
    obtain rfl : β.app a = β' := eq_of_heq hβ
    simp
  have h1 := happ (liftStrongTrans.{w} d) ha (π.whiskerLeft W)
    (catULift.{w}.obj (M.obj (π.obj a))) rfl
    (catULift.{w}.map (d.app a)) (W.app (π.obj a))
    HEq.rfl HEq.rfl
  rw [h1]
  rfl

/-- Evaluating the forward naturality component of a universe-lifted strong transformation
composed with a pseudofunctor reassociation `eqToHom` and a left-whiskered strong transformation. -/
theorem liftStrongTrans_comp_eqToHom_comp_whiskerLeft_naturality_hom_app_heq
    {K : Type u₁} [Bicategory.{w₁, v₁} K]
    {K' : Type u₂} [Bicategory.{w₂, v₂} K']
    (π : K' ⥤ᵖ K) {A : K' ⥤ᵖ Cat.{v, u}} {M : K ⥤ᵖ Cat.{v, u}} {N : K ⥤ᵖ Cat.{max v w, u}}
    (d : A ⟶ π.comp M)
    (ha : (π.comp M).comp catULift.{w} = π.comp (M.comp catULift.{w}))
    (W : M.comp catULift.{w} ⟶ N)
    {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{w}).obj a) :
    ((liftStrongTrans.{w} d ≫ eqToHom ha ≫ π.whiskerLeft W).naturality f).hom.toNatTrans.app ξ ≍
      (W.app (π.obj b)).toFunctor.map
        ((ULiftHom.up : M.obj (π.obj b) ⥤ ULiftHom.{w} (M.obj (π.obj b))).map
          ((d.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} ξ))) ≫
      (W.naturality (π.map f)).hom.toNatTrans.app
        (ULiftHom.objUp.{u, w} ((d.app a).toFunctor.obj (ULiftHom.objDown.{u, w} ξ))) := by
  have hcomp : ∀ {F G : K' ⥤ᵖ Cat.{max v w, u}} (h : F = G)
      (α : A.comp catULift.{w} ⟶ F) (β : G ⟶ π.comp N)
      (U : Cat.{max v w, u}) (hFu : F.obj b = U)
      (βb : U ⟶ (π.comp N).obj b) (hβb : β.app b ≍ βb)
      {u₁ u₂ : U}
      (hu₁ : (α.app b).toFunctor.obj (((A.comp catULift.{w}).map f).toFunctor.obj ξ) ≍ u₁)
      (hu₂ : (F.map f).toFunctor.obj ((α.app a).toFunctor.obj ξ) ≍ u₂)
      (mα : u₁ ⟶ u₂) (hmα : (α.naturality f).hom.toNatTrans.app ξ ≍ mα)
      (vG : G.obj a) (hvG : (α.app a).toFunctor.obj ξ ≍ vG)
      {w₂ : (π.comp N).obj b}
      (hw₂ : ((π.comp N).map f).toFunctor.obj ((β.app a).toFunctor.obj vG) = w₂)
      (nβ : βb.toFunctor.obj u₂ ⟶ w₂)
      (hnβ : (β.naturality f).hom.toNatTrans.app vG ≍ nβ),
      ((α ≫ eqToHom h ≫ β).naturality f).hom.toNatTrans.app ξ ≍
        βb.toFunctor.map mα ≫ nβ := by
    intro F G h α β U hFu βb hβb u₁ u₂ hu₁ hu₂ mα hmα vG hvG w₂ hw₂ nβ hnβ
    subst h hFu
    obtain rfl : β.app b = βb := eq_of_heq hβb
    obtain rfl : (α.app b).toFunctor.obj (((A.comp catULift.{w}).map f).toFunctor.obj ξ) = u₁ :=
      eq_of_heq hu₁
    obtain rfl : (F.map f).toFunctor.obj ((α.app a).toFunctor.obj ξ) = u₂ := eq_of_heq hu₂
    obtain rfl : (α.naturality f).hom.toNatTrans.app ξ = mα := eq_of_heq hmα
    obtain rfl : (α.app a).toFunctor.obj ξ = vG := eq_of_heq hvG
    subst hw₂
    obtain rfl : (β.naturality f).hom.toNatTrans.app ((α.app a).toFunctor.obj ξ) = nβ :=
      eq_of_heq hnβ
    apply heq_of_eq
    change ((α ≫ 𝟙 F ≫ β).naturality f).hom.toNatTrans.app ξ = _
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.id_naturality_hom_app]
    change (β.app b).toFunctor.map ((α.naturality f).hom.toNatTrans.app ξ) ≫
        (β.app b).toFunctor.map (𝟙 _) ≫
          (β.naturality f).hom.toNatTrans.app ((α.app a).toFunctor.obj ξ) = _
    simp
  have hnat : ((liftStrongTrans.{w} d).naturality f).hom.toNatTrans.app ξ =
      (ULiftHom.up : M.obj (π.obj b) ⥤ ULiftHom.{w} (M.obj (π.obj b))).map
        ((d.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} ξ)) := by
    have hcomp_inv : ∀ {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E) (x : catULift.{w}.obj C),
        ((catULift.{w}.mapComp F G).inv).toNatTrans.app x = 𝟙 _ := fun _ _ _ => rfl
    have hcomp_hom : ∀ {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E) (x : catULift.{w}.obj C),
        ((catULift.{w}.mapComp F G).hom).toNatTrans.app x = 𝟙 _ := fun _ _ _ => rfl
    change ((catULift.{w}.mapComp (A.map f) (d.app b)).inv).toNatTrans.app ξ ≫
        (catULift.{w}.map₂ (d.naturality f).hom).toNatTrans.app ξ ≫
        ((catULift.{w}.mapComp (d.app a) ((π.comp M).map f)).hom).toNatTrans.app ξ = _
    rw [hcomp_inv (A.map f) (d.app b) ξ, hcomp_hom (d.app a) ((π.comp M).map f) ξ]
    change 𝟙 _ ≫ (ULiftHom.up : M.obj (π.obj b) ⥤ ULiftHom.{w} (M.obj (π.obj b))).map
        ((d.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} ξ)) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  exact hcomp ha (liftStrongTrans.{w} d) (π.whiskerLeft W)
    (catULift.{w}.obj (M.obj (π.obj b))) rfl
    (W.app (π.obj b)) HEq.rfl
    (u₁ := ULiftHom.objUp.{u, w} ((d.app b).toFunctor.obj ((A.map f).toFunctor.obj (ULiftHom.objDown.{u, w} ξ))))
    (u₂ := ULiftHom.objUp.{u, w} ((M.map (π.map f)).toFunctor.obj ((d.app a).toFunctor.obj (ULiftHom.objDown.{u, w} ξ))))
    HEq.rfl HEq.rfl
    ((ULiftHom.up : M.obj (π.obj b) ⥤ ULiftHom.{w} (M.obj (π.obj b))).map
      ((d.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} ξ)))
    (heq_of_eq hnat)
    (ULiftHom.objUp.{u, w} ((d.app a).toFunctor.obj (ULiftHom.objDown.{u, w} ξ)))
    HEq.rfl
    (w₂ := (N.map (π.map f)).toFunctor.obj
      ((W.app (π.obj a)).toFunctor.obj (ULiftHom.objUp.{u, w} ((d.app a).toFunctor.obj (ULiftHom.objDown.{u, w} ξ)))))
    rfl
    ((W.naturality (π.map f)).hom.toNatTrans.app
      (ULiftHom.objUp.{u, w} ((d.app a).toFunctor.obj (ULiftHom.objDown.{u, w} ξ))))
    HEq.rfl

/-- Specialization of `liftStrongTrans_comp_eqToHom_comp_whiskerLeft_naturality_hom_app_heq` when
`W.app (π.obj b)` factors as `ULiftHom.down ⋙ R` and the forward naturality component of `W` at
`π.map f` is the identity. -/
theorem liftStrongTrans_comp_eqToHom_comp_whiskerLeft_naturality_of_id
    {K : Type u₁} [Bicategory.{w₁, v₁} K]
    {K' : Type u₂} [Bicategory.{w₂, v₂} K']
    (π : K' ⥤ᵖ K) {A : K' ⥤ᵖ Cat.{v, u}} {M : K ⥤ᵖ Cat.{v, u}} {N : K ⥤ᵖ Cat.{max v w, u}}
    (d : A ⟶ π.comp M)
    (ha : (π.comp M).comp catULift.{w} = π.comp (M.comp catULift.{w}))
    (W : M.comp catULift.{w} ⟶ N)
    {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{w}).obj a)
    (R : M.obj (π.obj b) ⥤ N.obj (π.obj b))
    (hWapp : (W.app (π.obj b)).toFunctor =
      (ULiftHom.down : ULiftHom.{w} (M.obj (π.obj b)) ⥤ M.obj (π.obj b)) ⋙ R)
    (hcod : (N.map (π.map f)).toFunctor.obj
        ((W.app (π.obj a)).toFunctor.obj
          (ULiftHom.objUp.{u, w} ((d.app a).toFunctor.obj (ULiftHom.objDown.{u, w} ξ)))) =
      R.obj ((M.map (π.map f)).toFunctor.obj ((d.app a).toFunctor.obj (ULiftHom.objDown.{u, w} ξ))))
    (hWnat : (W.naturality (π.map f)).hom.toNatTrans.app
        (ULiftHom.objUp.{u, w} ((d.app a).toFunctor.obj (ULiftHom.objDown.{u, w} ξ))) ≍
      𝟙 (R.obj ((M.map (π.map f)).toFunctor.obj
        ((d.app a).toFunctor.obj (ULiftHom.objDown.{u, w} ξ))))) :
    ((liftStrongTrans.{w} d ≫ eqToHom ha ≫ π.whiskerLeft W).naturality f).hom.toNatTrans.app ξ ≍
      R.map ((d.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} ξ)) := by
  have h1 := liftStrongTrans_comp_eqToHom_comp_whiskerLeft_naturality_hom_app_heq π d ha W f ξ
  have h2 : ∀ (F : ULiftHom.{w} (M.obj (π.obj b)) ⥤ N.obj (π.obj b))
      (hF : F = (ULiftHom.down : ULiftHom.{w} (M.obj (π.obj b)) ⥤ M.obj (π.obj b)) ⋙ R)
      {x y : M.obj (π.obj b)} (m : x ⟶ y) {z : N.obj (π.obj b)}
      (hz : z = R.obj y) (e : F.obj (ULiftHom.objUp.{u, w} y) ⟶ z)
      (he : e ≍ 𝟙 (R.obj y)),
      F.map ((ULiftHom.up : M.obj (π.obj b) ⥤ ULiftHom.{w} (M.obj (π.obj b))).map m) ≫ e ≍
        R.map m := by
    intro F hF x y m z hz e he
    subst hF hz
    obtain rfl : e = 𝟙 (R.obj y) := eq_of_heq he
    exact heq_of_eq (Category.comp_id (R.map m))
  exact h1.trans (h2 (W.app (π.obj b)).toFunctor hWapp
    ((d.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} ξ)) hcod _ hWnat)

/-- Precomposing with `ULiftHom.down` and postcomposing with `ShrinkHoms.inverse` is injective on
functors into `ShrinkHoms C`. -/
theorem functor_eq_of_uliftDown_comp_shrinkInverse_eq
    {D : Type u} [Category.{v} D] {C : Type u'} [Category.{v'} C] [LocallySmall.{w} C]
    {F G : D ⥤ ShrinkHoms C}
    (h : (ULiftHom.down : ULiftHom.{w'} D ⥤ D) ⋙ F ⋙ ShrinkHoms.inverse C =
         (ULiftHom.down : ULiftHom.{w'} D ⥤ D) ⋙ G ⋙ ShrinkHoms.inverse C) :
    F = G := by
  have hobj : ∀ X : D, F.obj X = G.obj X := fun X => by
    have hx : (ShrinkHoms.inverse C).obj (F.obj X) = (ShrinkHoms.inverse C).obj (G.obj X) :=
      congrArg (fun K => K.obj (ULiftHom.objUp.{u, w'} X)) h
    calc F.obj X = ShrinkHoms.toShrinkHoms (ShrinkHoms.fromShrinkHoms (F.obj X)) :=
          (ShrinkHoms.from_to _).symm
      _ = ShrinkHoms.toShrinkHoms (ShrinkHoms.fromShrinkHoms (G.obj X)) := congrArg _ hx
      _ = G.obj X := ShrinkHoms.from_to _
  refine Functor.ext hobj (fun X Y f => ?_)
  apply (ShrinkHoms.inverse C).map_injective
  have hmap := Functor.congr_hom h (ULift.up f : ULiftHom.objUp.{u, w'} X ⟶ ULiftHom.objUp.{u, w'} Y)
  dsimp only [Functor.comp_obj, Functor.comp_map, ULiftHom.down_obj, ULiftHom.down_map] at hmap
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact hmap

end HodgeAtoms.Stack
