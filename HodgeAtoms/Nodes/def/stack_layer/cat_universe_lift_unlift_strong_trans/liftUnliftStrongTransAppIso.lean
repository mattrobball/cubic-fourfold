module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u w₁ v₁ u₁

/-- The component isomorphism from a lifted unlifted strong transformation back to the original
strong transformation. -/
@[blueprint "def.stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso"]
def liftUnliftStrongTransAppIso {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}}
    (η : F.comp catULift.{w} ⟶ G.comp catULift.{w}) (a : B) :
    η.app a ≅ (liftStrongTrans (unliftStrongTrans η)).app a := by
  set_option backward.isDefEq.respectTransparency false in
    apply Cat.Hom.isoMk
  refine NatIso.ofComponents (fun _ => ?_) ?_
  · set_option backward.isDefEq.respectTransparency false in
      exact Iso.refl _
  · intro x y f
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    have hright :
        (ULiftHom.down ⋙ ((unliftStrongTrans η).app a).toFunctor ⋙ ULiftHom.up).map f =
          ULift.up (((unliftStrongTrans η).app a).toFunctor.map (ULiftHom.down.map f)) := by
      set_option backward.isDefEq.respectTransparency false in
        exact catULift_map_map ((unliftStrongTrans η).app a) f
    rw [hright, unliftStrongTrans_app_map]
    set_option backward.isDefEq.respectTransparency false in
      simp [liftStrongTrans_app, catULift_map_toFunctor, Functor.comp_map,
        ULiftHom.down, ULiftHom.up, ULift.up_down, ULift.down_up]

/-- The component isomorphisms from `liftUnliftStrongTransAppIso` are natural with respect to
the strong naturality constraints. -/
@[blueprint "def.stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso_naturality"]
theorem liftUnliftStrongTransAppIso_naturality {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}}
    (η : F.comp catULift.{w} ⟶ G.comp catULift.{w}) {a b : B} (f : a ⟶ b) :
    ((F.comp catULift).map f ◁ (liftUnliftStrongTransAppIso η b).hom) ≫
        ((liftStrongTrans (unliftStrongTrans η)).naturality f).hom =
      ((η.naturality f).hom) ≫
        ((liftUnliftStrongTransAppIso η a).hom ▷ (G.comp catULift).map f) := by
  set_option backward.isDefEq.respectTransparency false in
  have hApp : ∀ (c : B) (x : (F.comp catULift.{w}).obj c),
      (liftUnliftStrongTransAppIso η c).hom.toNatTrans.app x = 𝟙 _ := by
    intro c x
    set_option backward.isDefEq.respectTransparency false in
    rfl
  ext x
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, hApp,
    Functor.map_id, Category.id_comp, Category.comp_id]
  rw [liftStrongTrans_naturality]
  simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app]
  rw [catULift_mapComp_inv_app, catULift_mapComp_hom_app,
    PrelaxFunctor.map₂Iso_hom, catULift_map₂_app,
    unliftStrongTrans_naturality_hom_app]
  set_option backward.isDefEq.respectTransparency false in
  simp [ULiftHom.objDown]
  exact Category.id_comp _

end HodgeAtoms.Stack
