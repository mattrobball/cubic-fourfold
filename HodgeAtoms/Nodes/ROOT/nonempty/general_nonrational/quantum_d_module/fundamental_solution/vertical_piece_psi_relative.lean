module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.strong_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.exists_unique
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe w v u w₁ v₁ u₁

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The universe lift of an isomorphism of strong transformations is an isomorphism
of the lifted strong transformations. -/
theorem verticalRelative_liftStrongTrans_iso {D : Type u₁} [Bicategory.{w₁, v₁} D]
    {F G : D ⥤ᵖ Cat.{v, u}} {η θ : F ⟶ G} (e : η ≅ θ) :
    Nonempty (HodgeAtoms.Stack.liftStrongTrans.{w} η ≅
      HodgeAtoms.Stack.liftStrongTrans.{w} θ) := by
  set eapp : ∀ a, η.app a ≅ θ.app a := fun a =>
    ⟨e.hom.as.app a, e.inv.as.app a,
      by
        have h := congrArg (fun τ : η ⟶ η => τ.as.app a) (Iso.hom_inv_id e)
        exact h,
      by
        have h := congrArg (fun τ : θ ⟶ θ => τ.as.app a) (Iso.inv_hom_id e)
        exact h⟩ with heapp
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => HodgeAtoms.Stack.catULift.map₂Iso (eapp a)) (fun f => ?_)⟩
  apply Cat.Hom₂.ext
  ext x
  have hlift : ∀ {X Y : D ⥤ᵖ Cat.{v, u}} (η : X ⟶ Y) {s t : D} (f : s ⟶ t)
      (x : (X.comp HodgeAtoms.Stack.catULift.{w}).obj s),
      (((HodgeAtoms.Stack.liftStrongTrans.{w} η).naturality f).hom.toNatTrans.app x) =
        ULift.up ((η.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} x)) := by
    intro X Y η s t f x
    rw [HodgeAtoms.Stack.liftStrongTrans_naturality]
    simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Cat.Hom₂.comp_app,
      HodgeAtoms.Stack.catULift_mapComp_inv_app, HodgeAtoms.Stack.catULift_mapComp_hom_app,
      HodgeAtoms.Stack.catULift_map₂_app, Category.comp_id]
    exact Category.id_comp _
  have hnat := e.hom.as.naturality f
  have hobj := congrArg (fun τ => τ.toNatTrans.app (ULiftHom.objDown.{u, w} x)) hnat
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hobj
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    PrelaxFunctor.map₂Iso_hom, HodgeAtoms.Stack.catULift_map₂_app, hlift,
    HodgeAtoms.Stack.catULift_map_toFunctor,
    HodgeAtoms.Stack.catULift_map_map, Functor.comp_obj, ULiftHom.down_obj,
    ULiftHom.up_obj]
  have hcompobj : ∀ {X : D ⥤ᵖ Cat.{v, u}} {a b} (g : a ⟶ b)
      (x : (X.comp HodgeAtoms.Stack.catULift.{w}).obj a),
      ULiftHom.objDown.{u, w} (((X.comp HodgeAtoms.Stack.catULift.{w}).map g).toFunctor.obj x) =
        (X.map g).toFunctor.obj (ULiftHom.objDown.{u, w} x) := fun g x => rfl
  apply ULift.down_injective
  convert hobj using 2 <;>
    simp [heapp, hcompobj, HodgeAtoms.Stack.liftStrongTrans_app,
      HodgeAtoms.Stack.catULift_map_toFunctor, HodgeAtoms.Stack.catULift_map_map] <;>
    first
      | rfl
      | (congr 1; exact hcompobj f x)
      | (congr 1; simp [HodgeAtoms.Stack.liftStrongTrans_app,
          HodgeAtoms.Stack.catULift_map_toFunctor])

/-- Lifting a forgetful strong transformation to the marked curve stack through
`Pseudofunctor.StrongTrans.toShrinkHoms`, then transporting back to marked curve
families, recovers the original forgetful transformation. -/
theorem verticalRelative_lift_toShrinkHoms_comp {S : Scheme.{0}} (n : ℕ)
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (α : (F.comp HodgeAtoms.Stack.catULift.{1}).StrongTrans
      ((Over.forget S).op.toPseudofunctor.comp (HodgeAtoms.Stack.markedCurveFamilies.{0} n))) :
    Nonempty (HodgeAtoms.Stack.liftStrongTrans.{1}
        (Pseudofunctor.StrongTrans.toShrinkHoms (Over.forget S).op.toPseudofunctor F
          (HodgeAtoms.Stack.markedCurveFamilies.{0} n) α :
          F ⟶ (Over.forget S).op.toPseudofunctor.comp
            (HodgeAtoms.Stack.markedCurveStack.{0} n))
      ≫ HodgeAtoms.Stack.markedCurveStackLiftToFamilies n S ≅ α) := by
  classical
  set t : F ⟶ (Over.forget S).op.toPseudofunctor.comp
      (HodgeAtoms.Stack.markedCurveStack.{0} n) :=
    Pseudofunctor.StrongTrans.toShrinkHoms (Over.forget S).op.toPseudofunctor F
      (HodgeAtoms.Stack.markedCurveFamilies.{0} n) α with ht
  have happ : ∀ T, ((HodgeAtoms.Stack.liftStrongTrans.{1} t ≫
        HodgeAtoms.Stack.markedCurveStackLiftToFamilies n S).app T).toFunctor =
      (α.app T).toFunctor := by
    intro T
    simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
      HodgeAtoms.Stack.liftStrongTrans_app, HodgeAtoms.Stack.catULift_map_toFunctor,
      markedCurveStackLiftToFamilies_app_eq]
    rw [ht]
    apply CategoryTheory.Functor.ext
    · intro x y φ
      simp only [Functor.comp_map, Pseudofunctor.StrongTrans.toShrinkHoms_app_map,
        ShrinkHoms.functor_map, ShrinkHoms.inverse_map, ULiftHom.down_map]
      exact Equiv.symm_apply_apply _ _
    · intro x
      simp [Pseudofunctor.StrongTrans.toShrinkHoms_app_obj]
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun T => ?_) (fun f => ?_)⟩
  · exact Cat.Hom.isoMk (eqToIso (happ T))
  · apply Cat.Hom₂.ext
    ext ξ
    have hlift : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b)
        (ξ : (F.comp HodgeAtoms.Stack.catULift.{1}).obj a),
        (((HodgeAtoms.Stack.liftStrongTrans.{1} t).naturality f).hom.toNatTrans.app ξ) =
          ULift.up ((t.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} ξ)) := by
      intro a b f ξ
      rw [HodgeAtoms.Stack.liftStrongTrans_naturality]
      simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Cat.Hom₂.comp_app,
        HodgeAtoms.Stack.catULift_mapComp_inv_app, HodgeAtoms.Stack.catULift_mapComp_hom_app,
        HodgeAtoms.Stack.catULift_map₂_app, Category.comp_id]
      exact Category.id_comp _
    have hWnat := markedCurveStackLiftToFamilies_naturality_app_heq n S f
      ((t.app _).toFunctor.obj (ULiftHom.objDown.{1, 1} ξ))
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app, eqToHom_map,
      hlift, markedCurveStackLiftToFamilies_app_eq, Functor.comp_map, ULiftHom.down_map,
      Pseudofunctor.StrongTrans.toShrinkHoms_naturality_inverse_app,
      HodgeAtoms.Stack.liftStrongTrans_app, HodgeAtoms.Stack.catULift_map_toFunctor,
      Functor.comp_obj, ULiftHom.down_obj, ULiftHom.up_obj, objUp_objDown]
    rw [eq_of_heq hWnat]
    have hinv_t : (ShrinkHoms.inverse ((HodgeAtoms.Stack.markedCurveFamilies.{0} n).obj
        ((Over.forget S).op.toPseudofunctor.obj _))).map
        ((t.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} ξ)) =
      (α.naturality f).hom.toNatTrans.app ξ :=
      Pseudofunctor.StrongTrans.toShrinkHoms_naturality_inverse_app
        (Over.forget S).op.toPseudofunctor F (HodgeAtoms.Stack.markedCurveFamilies.{0} n) α f
        (ULiftHom.objDown.{1, 1} ξ)
    erw [hinv_t]
    simp
    try exact (Category.comp_id _).symm

end HodgeAtoms
