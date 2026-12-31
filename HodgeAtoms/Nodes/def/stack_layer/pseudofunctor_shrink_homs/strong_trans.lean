module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.api

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

universe u₁ v₁ w₁ u₂ v₂ w₂ v u w

namespace CategoryTheory.Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
variable {C : Type u₂} [Bicategory.{w₂, v₂} C]
variable (J : A ⥤ᵖ C)
variable (F : A ⥤ᵖ Cat.{v, u})
variable (G : C ⥤ᵖ Cat.{max v w, u}) [∀ c, LocallySmall.{v} (G.obj c)]

set_option backward.isDefEq.respectTransparency false in
/-- Transport a strong transformation `α : F.comp catULift ⟶ J.comp G` into a strong
transformation `F ⟶ J.comp (shrinkHoms G)` by shrinking the hom sets of the target on the
left and lowering the source through `ULiftHom`. -/
noncomputable abbrev toShrinkHoms
    (α : (F.comp HodgeAtoms.Stack.catULift.{w}).StrongTrans (J.comp G)) :
    F.StrongTrans (J.comp (HodgeAtoms.Stack.Pseudofunctor.shrinkHoms.{v} G)) := by
  classical
  let appFun : ∀ T : A, F.obj T ⥤ ShrinkHoms (G.obj (J.obj T)) := fun T =>
    ULiftHom.up ⋙ (α.app T).toFunctor ⋙ ShrinkHoms.functor (G.obj (J.obj T))
  have happFun_obj : ∀ (T : A) (x : F.obj T),
      (appFun T).obj x =
        (ShrinkHoms.functor (G.obj (J.obj T))).obj
          ((α.app T).toFunctor.obj (ULiftHom.objUp.{u, w} x : ULiftHom.{w} (F.obj T))) := by
    intro T x
    rfl
  have happFun_map : ∀ (T : A) {x y : F.obj T} (f : x ⟶ y),
      (appFun T).map f =
        (ShrinkHoms.functor (G.obj (J.obj T))).map
          ((α.app T).toFunctor.map ((ULiftHom.up : (F.obj T : Type u) ⥤ ULiftHom.{w} (F.obj T)).map f)) := by
    intro T x y f
    rfl
  have hSH_map_functor : ∀ {a b : C} (f : a ⟶ b),
      ((HodgeAtoms.Stack.Pseudofunctor.shrinkHoms.{v} G).map f).toFunctor =
        ShrinkHoms.inverse (G.obj a) ⋙ (G.map f).toFunctor ⋙
          ShrinkHoms.functor (G.obj b) := by
    intro a b f
    rfl
  have hComp_map : ∀ {T T' : A} (f : T ⟶ T'),
      (J.comp (HodgeAtoms.Stack.Pseudofunctor.shrinkHoms.{v} G)).map f =
        (HodgeAtoms.Stack.Pseudofunctor.shrinkHoms.{v} G).map (J.map f) := by
    intro T T' f
    rfl
  have hCompG_map : ∀ {T T' : A} (f : T ⟶ T'),
      (J.comp G).map f = G.map (J.map f) := by
    intro T T' f
    rfl
  have hCompUL_map : ∀ {T T' : A} (f : T ⟶ T'),
      (F.comp HodgeAtoms.Stack.catULift.{w}).map f =
        HodgeAtoms.Stack.catULift.{w}.map (F.map f) := by
    intro T T' f
    rfl
  have hCompUL_map₂ : ∀ {T T' : A} {f g : T ⟶ T'} (η : f ⟶ g),
      (F.comp HodgeAtoms.Stack.catULift.{w}).map₂ η =
        HodgeAtoms.Stack.catULift.{w}.map₂ (F.map₂ η) := by
    intro T T' f g η
    rfl
  have hCompG_map₂ : ∀ {T T' : A} {f g : T ⟶ T'} (η : f ⟶ g),
      (J.comp G).map₂ η = G.map₂ (J.map₂ η) := by
    intro T T' f g η
    rfl
  have hComp_map₂ : ∀ {T T' : A} {f g : T ⟶ T'} (η : f ⟶ g),
      (J.comp (HodgeAtoms.Stack.Pseudofunctor.shrinkHoms.{v} G)).map₂ η =
        (HodgeAtoms.Stack.Pseudofunctor.shrinkHoms.{v} G).map₂ (J.map₂ η) := by
    intro T T' f g η
    rfl
  have hup_map : ∀ {D : Type u} [Category.{v} D] {x y : D} (f : x ⟶ y),
      (ULiftHom.up : D ⥤ ULiftHom.{w} D).map f = ULift.up f := by
    intro D _ x y f
    rfl
  have hSH_map₂ : ∀ {b b' : C} {f g : b ⟶ b'}
      (η : f ⟶ g) (X : ShrinkHoms (G.obj b)),
      ((HodgeAtoms.Stack.Pseudofunctor.shrinkHoms.{v} G).map₂ η).toNatTrans.app X =
        (ShrinkHoms.functor (G.obj b')).map
          ((G.map₂ η).toNatTrans.app
            ((ShrinkHoms.inverse (G.obj b)).obj X)) := by
    intro b b' f g η X
    rfl
  have hSH_mapId : ∀ (b : C) (X : ShrinkHoms (G.obj b)),
      ((HodgeAtoms.Stack.Pseudofunctor.shrinkHoms.{v} G).mapId b).hom.toNatTrans.app X =
        (ShrinkHoms.functor (G.obj b)).map
          ((G.mapId b).hom.toNatTrans.app
            ((ShrinkHoms.inverse (G.obj b)).obj X)) := by
    intro b X
    rfl
  have hSH_mapComp : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
      (X : ShrinkHoms (G.obj a)),
      ((HodgeAtoms.Stack.Pseudofunctor.shrinkHoms.{v} G).mapComp f g).hom.toNatTrans.app X =
        (ShrinkHoms.functor (G.obj c)).map
          ((G.mapComp f g).hom.toNatTrans.app
            ((ShrinkHoms.inverse (G.obj a)).obj X)) := by
    intro a b c f g X
    rfl
  let natIso : ∀ {T T' : A} (f : T ⟶ T'),
      F.map f ≫ (appFun T').toCatHom ≅
        (appFun T).toCatHom ≫
          (J.comp (HodgeAtoms.Stack.Pseudofunctor.shrinkHoms.{v} G)).map f := by
    intro T T' f
    let e0 := Cat.Hom.toNatIso (α.naturality f)
    let eL := Functor.isoWhiskerLeft
      (ULiftHom.up : (F.obj T : Type u) ⥤ ULiftHom.{w} (F.obj T)) e0
    let eL' := Functor.isoWhiskerRight eL (ShrinkHoms.functor (G.obj (J.obj T')))
    let P : F.obj T ⥤ G.obj (J.obj T) :=
      (ULiftHom.up : (F.obj T : Type u) ⥤ ULiftHom.{w} (F.obj T)) ⋙
        (α.app T).toFunctor
    let H : G.obj (J.obj T) ⥤ ShrinkHoms (G.obj (J.obj T')) :=
      (G.map (J.map f)).toFunctor ⋙ ShrinkHoms.functor (G.obj (J.obj T'))
    let eUnit := (ShrinkHoms.equivalence (G.obj (J.obj T))).unitIso
    let eR := Functor.isoWhiskerLeft P (Functor.isoWhiskerRight eUnit H)
    exact Cat.Hom.isoMk (eL' ≪≫ eR)
  have hnatIso_comp : ∀ {T T'} (f : T ⟶ T') (x : F.obj T),
      (natIso f).hom.toNatTrans.app x =
        (ShrinkHoms.functor (G.obj (J.obj T'))).map
          ((Cat.Hom.toNatIso (α.naturality f)).hom.app (ULiftHom.objUp.{u, w} x : ULiftHom.{w} (F.obj T))) := by
    intro T T' f x
    dsimp (config := { instances := true }) only [natIso]
    simp (config := { instances := true }) only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      ShrinkHoms.equivalence_unitIso, NatIso.ofComponents_hom_app,
      Iso.refl_hom, Functor.comp_map, Functor.map_id, ULiftHom.up_obj,
      Category.id_comp]
    exact Category.comp_id _
  have hnatIso_comp' : ∀ {T T'} (f : T ⟶ T') (x : F.obj T),
      (natIso f).hom.toNatTrans.app x =
        (ShrinkHoms.functor (G.obj (J.obj T'))).map ((α.naturality f).hom.toNatTrans.app (ULiftHom.objUp.{u, w} x : ULiftHom.{w} (F.obj T))) := by
    intro T T' f x
    rw [hnatIso_comp f x, Cat.Hom.toNatIso_hom]
  have hUL_mapId : ∀ (D : Cat.{v, u}) (y : ULiftHom.{w} D),
      ((HodgeAtoms.Stack.catULift.{w}).mapId D).hom.toNatTrans.app y = 𝟙 y := by
    intro D y
    have eqToHom_self : ∀ {C : Type u} [Category.{max v w} C] {X : C} (h : X = X),
        eqToHom h = 𝟙 X := by
      intro C _ X h
      cases h
      rfl
    change ((eqToIso _ : HodgeAtoms.Stack.catULift.{w}.map (𝟙 D) ≅
      𝟙 (HodgeAtoms.Stack.catULift.{w}.obj D)).hom.toNatTrans.app y = 𝟙 y)
    simp (config := { instances := true }) only [eqToIso.hom, Cat.eqToHom_app]
    exact eqToHom_self _
  have hF_mapId : ∀ (a : A) (y : ULiftHom.{w} (F.obj a)),
      ((F.comp HodgeAtoms.Stack.catULift.{w}).mapId a).hom.toNatTrans.app y =
        ULift.up ((F.mapId a).hom.toNatTrans.app (ULiftHom.objDown y)) := by
    intro a y
    rw [Pseudofunctor.comp_mapId]
    simp (config := { instances := true }) only [Iso.trans_hom, Cat.Hom₂.comp_app, PrelaxFunctor.map₂Iso_hom,
      HodgeAtoms.Stack.catULift_map₂_app, hUL_mapId, Category.comp_id]
    exact Category.comp_id _
  have hF_mapComp : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c)
      (y : ULiftHom.{w} (F.obj a)),
      ((F.comp HodgeAtoms.Stack.catULift.{w}).mapComp f g).hom.toNatTrans.app y =
        ULift.up ((F.mapComp f g).hom.toNatTrans.app (ULiftHom.objDown y)) := by
    intro a b c f g y
    rw [Pseudofunctor.comp_mapComp]
    simp (config := { instances := true }) only [Iso.trans_hom, Cat.Hom₂.comp_app, PrelaxFunctor.map₂Iso_hom,
      HodgeAtoms.Stack.catULift_map₂_app, HodgeAtoms.Stack.catULift_mapComp_hom_app,
      Category.comp_id]
  refine
    { app := fun T => (appFun T).toCatHom
      naturality := fun f => natIso f
      naturality_naturality := ?_
      naturality_id := ?_
      naturality_comp := ?_ }
  · set_option backward.isDefEq.respectTransparency false in
    intro a b f g η
    apply Cat.Hom₂.ext
    ext x
    apply (ShrinkHoms.inverse (G.obj (J.obj b))).map_injective
    have hα := congrArg (fun β => β.toNatTrans.app (ULiftHom.objUp.{u, w} x : ULiftHom.{w} (F.obj a)))
      (α.naturality_naturality η)
    simp (config := { instances := true }) only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hα ⊢
    simp (config := { instances := true }) only [hnatIso_comp']
    simp (config := { instances := true }) only [Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapComp, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, Cat.Hom₂.comp_app,
      hComp_map, hComp_map₂, hCompG_map, hCompG_map₂, hCompUL_map, hCompUL_map₂] at hα ⊢
    simp (config := { instances := true }) only [hSH_map₂, hSH_mapId, hSH_mapComp, hSH_map_functor,
      hUL_mapId, hF_mapId, hF_mapComp,
      HodgeAtoms.Stack.catULift_map₂_app, HodgeAtoms.Stack.catULift_mapComp_hom_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_inv_app, Cat.associator_hom_app, Cat.associator_inv_app] at hα ⊢
    simp (config := { instances := true }) only [Functor.comp_map, Functor.map_comp, Cat.Hom.comp_map,
      Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor, Cat.Hom.id_map,
      Cat.Hom₂.id_app, Cat.Hom₂.comp_app] at hα ⊢
    simp (config := { instances := true }) only [happFun_obj, happFun_map] at hα ⊢
    simp (config := { instances := true }) only [HodgeAtoms.Stack.shrinkHoms_inverse_map_functor_map,
      ShrinkHoms.to_from, Functor.comp_obj, ShrinkHoms.functor_obj,
      ShrinkHoms.inverse_obj, HodgeAtoms.Stack.catULift_map_toFunctor, ULiftHom.up_obj,
      objDown_objUp, hup_map, Functor.map_id, Category.id_comp, Category.comp_id,
      eqToHom_refl] at hα ⊢
    exact hα
  · set_option backward.isDefEq.respectTransparency false in
    intro a
    apply Cat.Hom₂.ext
    ext x
    apply (ShrinkHoms.inverse (G.obj (J.obj a))).map_injective
    let x' : ↑((F.comp HodgeAtoms.Stack.catULift.{w}).obj a) := ULiftHom.objUp.{u, w} x
    have hα := congrArg (fun β => β.toNatTrans.app x')
      (α.naturality_id a)
    simp (config := { instances := true }) only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app] at hα
    simp (config := { instances := true }) only [Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapComp, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, Cat.Hom₂.comp_app,
      hComp_map, hComp_map₂, hCompG_map, hCompG_map₂, hCompUL_map, hCompUL_map₂] at hα
    simp (config := { instances := true }) only [hSH_map₂, hSH_mapId, hSH_mapComp, hSH_map_functor,
      hUL_mapId, hF_mapId, hF_mapComp,
      HodgeAtoms.Stack.catULift_map₂_app, HodgeAtoms.Stack.catULift_mapComp_hom_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_inv_app, Cat.associator_hom_app, Cat.associator_inv_app] at hα
    simp (config := { instances := true }) only [Functor.comp_map, Functor.map_comp, Cat.Hom.comp_map,
      Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor, Cat.Hom.id_map,
      Cat.Hom₂.id_app, Cat.Hom₂.comp_app] at hα
    have hmid : (α.app a).toFunctor.map (𝟙 x') = 𝟙 ((α.app a).toFunctor.obj x') :=
      (α.app a).toFunctor.map_id x'
    rw [hmid] at hα
    simp (config := { instances := true }) only [Category.comp_id, Category.id_comp,
      eqToHom_refl] at hα
    simp (config := { instances := true }) only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app]
    simp (config := { instances := true }) only [hnatIso_comp']
    simp (config := { instances := true }) only [Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapComp, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, Cat.Hom₂.comp_app,
      hComp_map, hComp_map₂, hCompG_map, hCompG_map₂, hCompUL_map, hCompUL_map₂]
    simp (config := { instances := true }) only [hSH_map₂, hSH_mapId, hSH_mapComp, hSH_map_functor,
      hUL_mapId, hF_mapId, hF_mapComp,
      HodgeAtoms.Stack.catULift_map₂_app, HodgeAtoms.Stack.catULift_mapComp_hom_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_inv_app, Cat.associator_hom_app, Cat.associator_inv_app]
    simp (config := { instances := true }) only [Functor.comp_map, Functor.map_comp, Cat.Hom.comp_map,
      Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor, Cat.Hom.id_map,
      Cat.Hom₂.id_app, Cat.Hom₂.comp_app]
    simp (config := { instances := true }) only [happFun_obj, happFun_map]
    simp (config := { instances := true }) only [HodgeAtoms.Stack.shrinkHoms_inverse_map_functor_map,
      ShrinkHoms.to_from, Functor.comp_obj, ShrinkHoms.functor_obj,
      ShrinkHoms.inverse_obj, HodgeAtoms.Stack.catULift_map_toFunctor, ULiftHom.up_obj,
      objDown_objUp, hup_map, Functor.map_id, Category.id_comp, Category.comp_id,
      eqToHom_refl]
    rw [show (α.app a).toFunctor.map { down := (F.mapId a).hom.toNatTrans.app x } =
        (α.app a).toFunctor.map { down := (F.mapId a).hom.toNatTrans.app x } ≫
          𝟙 ((α.app a).toFunctor.obj (ULiftHom.objUp.{u, w} x : ULiftHom.{w} (F.obj a))) from (Category.comp_id _).symm]
    change (α.naturality (𝟙 a)).hom.toNatTrans.app x' ≫
        (G.map₂ (J.mapId a).hom).toNatTrans.app ((α.app a).toFunctor.obj x') ≫
        (G.mapId (J.obj a)).hom.toNatTrans.app ((α.app a).toFunctor.obj x') =
      (α.app a).toFunctor.map { down := (F.mapId a).hom.toNatTrans.app (ULiftHom.objDown.{u, w} x') } ≫
        𝟙 ((α.app a).toFunctor.obj x')
    exact hα
  · set_option backward.isDefEq.respectTransparency false in
    intro a b c f g
    apply Cat.Hom₂.ext
    ext x
    apply (ShrinkHoms.inverse (G.obj (J.obj c))).map_injective
    let x' : ↑((F.comp HodgeAtoms.Stack.catULift.{w}).obj a) := ULiftHom.objUp.{u, w} x
    have hα := congrArg (fun β => β.toNatTrans.app x')
      (α.naturality_comp f g)
    simp (config := { instances := true }) only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app] at hα
    simp (config := { instances := true }) only [Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapComp, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, Cat.Hom₂.comp_app,
      hComp_map, hComp_map₂, hCompG_map, hCompG_map₂, hCompUL_map, hCompUL_map₂] at hα
    simp (config := { instances := true }) only [hSH_map₂, hSH_mapId, hSH_mapComp, hSH_map_functor,
      hUL_mapId, hF_mapId, hF_mapComp,
      HodgeAtoms.Stack.catULift_map₂_app, HodgeAtoms.Stack.catULift_mapComp_hom_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_inv_app, Cat.associator_hom_app, Cat.associator_inv_app] at hα
    simp (config := { instances := true }) only [Functor.comp_map, Functor.map_comp, Cat.Hom.comp_map,
      Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor, Cat.Hom.id_map,
      Cat.Hom₂.id_app, Cat.Hom₂.comp_app] at hα
    simp (config := { instances := true }) only [Functor.map_id, Category.comp_id,
      Category.id_comp, eqToHom_refl] at hα
    simp (config := { instances := true }) only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      Cat.Hom.comp_toFunctor, Cat.Hom.comp_map]
    simp (config := { instances := true }) only [hnatIso_comp']
    simp (config := { instances := true }) only [Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapComp, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, Cat.Hom₂.comp_app,
      hComp_map, hComp_map₂, hCompG_map, hCompG_map₂, hCompUL_map, hCompUL_map₂]
    simp (config := { instances := true }) only [hSH_map₂, hSH_mapId, hSH_mapComp, hSH_map_functor,
      hUL_mapId, hF_mapId, hF_mapComp,
      HodgeAtoms.Stack.catULift_map₂_app, HodgeAtoms.Stack.catULift_mapComp_hom_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_inv_app, Cat.associator_hom_app, Cat.associator_inv_app]
    simp (config := { instances := true }) only [Functor.comp_map, Functor.map_comp, Cat.Hom.comp_map,
      Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor, Cat.Hom.id_map,
      Cat.Hom₂.id_app, Cat.Hom₂.comp_app]
    simp (config := { instances := true }) only [happFun_obj, happFun_map]
    simp (config := { instances := true }) only [HodgeAtoms.Stack.shrinkHoms_inverse_map_functor_map,
      ShrinkHoms.to_from, Functor.comp_obj, ShrinkHoms.functor_obj,
      ShrinkHoms.inverse_obj, HodgeAtoms.Stack.catULift_map_toFunctor, ULiftHom.up_obj,
      objDown_objUp, hup_map, Functor.map_id, Category.id_comp, Category.comp_id,
      eqToHom_refl]
    change (α.naturality (f ≫ g)).hom.toNatTrans.app x' ≫
        (G.map₂ (J.mapComp f g).hom).toNatTrans.app ((α.app a).toFunctor.obj x') ≫
        (G.mapComp (J.map f) (J.map g)).hom.toNatTrans.app ((α.app a).toFunctor.obj x') =
      (α.app c).toFunctor.map { down := (F.mapComp f g).hom.toNatTrans.app (ULiftHom.objDown.{u, w} x') } ≫
        (α.naturality g).hom.toNatTrans.app
          (((F.comp HodgeAtoms.Stack.catULift.{w}).map f).toFunctor.obj x') ≫
        (ShrinkHoms.inverse (G.obj (J.obj c))).map
          (((ShrinkHoms.inverse (G.obj (J.obj b)) ⋙ (G.map (J.map g)).toFunctor ⋙
            ShrinkHoms.functor (G.obj (J.obj c))).map
              ((ShrinkHoms.functor (G.obj (J.obj b))).map
                ((α.naturality f).hom.toNatTrans.app x'))))
    simp (config := { instances := true }) only [Functor.comp_map,
      HodgeAtoms.Stack.shrinkHoms_inverse_map_functor_map]
    change (α.naturality (f ≫ g)).hom.toNatTrans.app x' ≫
        (G.map₂ (J.mapComp f g).hom).toNatTrans.app ((α.app a).toFunctor.obj x') ≫
        (G.mapComp (J.map f) (J.map g)).hom.toNatTrans.app ((α.app a).toFunctor.obj x') =
      (α.app c).toFunctor.map { down := (F.mapComp f g).hom.toNatTrans.app (ULiftHom.objDown.{u, w} x') } ≫
        (α.naturality g).hom.toNatTrans.app
          (((F.comp HodgeAtoms.Stack.catULift.{w}).map f).toFunctor.obj x') ≫
        ((J.comp G).map g).toFunctor.map ((α.naturality f).hom.toNatTrans.app x')
    exact hα

/-- The value of the component functor of `toShrinkHoms` on a morphism: it is the shrunk
image of the corresponding component of `α` on the lifted morphism. -/
@[simp] theorem toShrinkHoms_app_map
    (α : (F.comp HodgeAtoms.Stack.catULift.{w}).StrongTrans (J.comp G))
    (T : A) {x y : F.obj T} (f : x ⟶ y) :
    ((toShrinkHoms J F G α).app T).toFunctor.map f =
      (ShrinkHoms.functor (G.obj (J.obj T))).map
        ((α.app T).toFunctor.map (ULift.up f)) := by
  unfold toShrinkHoms
  rfl

/-- The value of the component functor of `toShrinkHoms` on an object: it is the shrunk
image of the corresponding value of `α` on the lifted object. -/
@[simp] theorem toShrinkHoms_app_obj
    (α : (F.comp HodgeAtoms.Stack.catULift.{w}).StrongTrans (J.comp G))
    (T : A) (x : F.obj T) :
    ((toShrinkHoms J F G α).app T).toFunctor.obj x =
      (ShrinkHoms.functor (G.obj (J.obj T))).obj
        ((α.app T).toFunctor.obj (ULiftHom.objUp.{u, w} x)) := by
  unfold toShrinkHoms
  rfl

/-- The component of the naturality isomorphism of `toShrinkHoms` is the shrunk image of the
corresponding component of the naturality isomorphism of `α`. -/
@[simp] theorem toShrinkHoms_naturality_hom_app
    (α : (F.comp HodgeAtoms.Stack.catULift.{w}).StrongTrans (J.comp G))
    {T T' : A} (f : T ⟶ T') (x : F.obj T) :
    (((toShrinkHoms J F G α).naturality f).hom.toNatTrans.app x) =
      (ShrinkHoms.functor (G.obj (J.obj T'))).map
        ((Cat.Hom.toNatIso (α.naturality f)).hom.app
          (ULiftHom.objUp.{u, w} x : ULiftHom.{w} (F.obj T))) := by
  unfold toShrinkHoms
  dsimp (config := { instances := true }) only
  simp (config := { instances := true }) only [Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    ShrinkHoms.equivalence_unitIso, NatIso.ofComponents_hom_app,
    Iso.refl_hom, Functor.comp_map, Functor.map_id, ULiftHom.up_obj,
    Category.id_comp]
  exact Category.comp_id _

/-- Applying the inverse of `ShrinkHoms.functor` to a component of the naturality isomorphism
of `toShrinkHoms` recovers the corresponding component of the naturality isomorphism of `α`. -/
@[simp] theorem toShrinkHoms_naturality_inverse_app
    (α : (F.comp HodgeAtoms.Stack.catULift.{w}).StrongTrans (J.comp G))
    {T T' : A} (f : T ⟶ T') (x : F.obj T) :
    (ShrinkHoms.inverse (G.obj (J.obj T'))).map
      (((toShrinkHoms J F G α).naturality f).hom.toNatTrans.app x) =
    (α.naturality f).hom.toNatTrans.app (ULiftHom.objUp.{u, w} x) := by
  rw [toShrinkHoms_naturality_hom_app]
  rw [Cat.Hom.toNatIso_hom]
  exact HodgeAtoms.Stack.shrinkHoms_inverse_map_functor_map _

end CategoryTheory.Pseudofunctor.StrongTrans
