module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_private.helpers_1
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_private.helpers_2
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiberMap
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiber_pull_obj
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.totalObj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r v







/- Scheme-slice specialization of `GroupPresheafSliceAction` to the group presheaf of points. -/













/-- Naturality of `act.fiberMap` with respect to any morphism satisfying the pullback lift
factorization `ψ'.1 ≫ lift_b = lift_a ≫ ψ.1`. -/
theorem StrictSliceGroupAction.fiber_pull_map {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F) {V V' : Scheme.{u}} (h : V' ⟶ V)
    {a b : (totalProj F).Fiber V} (ψ : a ⟶ b)
    (ψ' : (SliceExtension.pull h).obj a ⟶ (SliceExtension.pull h).obj b)
    {ga : (yonedaGrp.obj T).obj (op a.1.base)}
    {gb : (yonedaGrp.obj T).obj (op b.1.base)}
    {ga' : (yonedaGrp.obj T).obj (op ((SliceExtension.pull h).obj a).1.base)}
    {gb' : (yonedaGrp.obj T).obj (op ((SliceExtension.pull h).obj b).1.base)}
    (hga : (yonedaGrp.obj T).map ψ.1.base.op gb = ga)
    (hga' : (yonedaGrp.obj T).map ψ'.1.base.op gb' = ga')
    (hpa : (yonedaGrp.obj T).map
        (Over.homMk (h ≫ eqToHom a.2.symm) (by
          rcases a with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V at hleft
          subst U
          change (h ≫ eqToHom (rfl : V = V)) ≫ fU = h ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
        ((SliceExtension.pull h).obj a).1.base ⟶ a.1.base).op ga = ga')
    (hpb : (yonedaGrp.obj T).map
        (Over.homMk (h ≫ eqToHom b.2.symm) (by
          rcases b with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V at hleft
          subst U
          change (h ≫ eqToHom (rfl : V = V)) ≫ fU = h ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
        ((SliceExtension.pull h).obj b).1.base ⟶ b.1.base).op gb = gb')
    (hψ' : ψ' = (SliceExtension.pull h).map ψ) :
    act.fiberMap ψ' hga' ≫
        eqToHom (act.fiber_pull_obj h b gb gb' hpb).symm =
      eqToHom (act.fiber_pull_obj h a ga ga' hpa).symm ≫
        (SliceExtension.pull h).map (act.fiberMap ψ hga) := by
  have ha_eq := act.fiber_pull_obj h a ga ga' hpa
  have hb_eq := act.fiber_pull_obj h b gb gb' hpb
  let ab := act.fiberObj b gb
  let lift_b :=
    Eq.mp (congrArg (fun c => ((SliceExtension.pull h).obj ab).1 ⟶ Subtype.val c)
        (SliceExtension.mk_eta ab))
      (Pseudofunctor.CoGrothendieck.cartesianLift
        ((SliceExtension.base_eq ab).symm ▸ ab.1.fiber)
        (Over.homMk h rfl : Over.mk (h ≫ SliceExtension.g ab) ⟶ Over.mk (SliceExtension.g ab)))
  let lift_a_orig : ((SliceExtension.pull h).obj a).1 ⟶ a.1 :=
    Eq.mp (congrArg (fun c => ((SliceExtension.pull h).obj a).1 ⟶ Subtype.val c)
        (SliceExtension.mk_eta a))
      (Pseudofunctor.CoGrothendieck.cartesianLift
        ((SliceExtension.base_eq a).symm ▸ a.1.fiber)
        (Over.homMk h rfl : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a)))
  let lift_b_orig : ((SliceExtension.pull h).obj b).1 ⟶ b.1 :=
    Eq.mp (congrArg (fun c => ((SliceExtension.pull h).obj b).1 ⟶ Subtype.val c)
        (SliceExtension.mk_eta b))
      (Pseudofunctor.CoGrothendieck.cartesianLift
        ((SliceExtension.base_eq b).symm ▸ b.1.fiber)
        (Over.homMk h rfl : Over.mk (h ≫ SliceExtension.g b) ⟶ Over.mk (SliceExtension.g b)))
  suffices hsuff :
      (SliceExtension.pull h).map (act.fiberMap ψ hga) =
        eqToHom ha_eq ≫ act.fiberMap ψ' hga' ≫ eqToHom hb_eq.symm by
    rw [hsuff, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  refine @SliceExtension.ext_of_cart _ _ _ F _ _ _ _ _ h lift_b
    (SliceExtension.cart_isStronglyCartesian h ab) _ _ ?_
  rcases act.fiber_cart h a ga ga' hpa with ⟨hgx, hcx⟩
  rcases act.fiber_cart h b gb gb' hpb with ⟨hgy, hcy⟩
  have hfac_act := SliceExtension.pullMap_fac h (act.fiberMap ψ hga)
  have hfac_orig : ψ'.1 ≫ lift_b_orig = lift_a_orig ≫ ψ.1 := by
    rw [hψ']
    exact SliceExtension.pullMap_fac h ψ
  change ((SliceExtension.pull h).map (act.fiberMap ψ hga)).1 ≫ lift_b = _
  rw [hfac_act]
  erw [SliceExtension.comp_val, SliceExtension.comp_val,
    SliceExtension.eqToHom_val, SliceExtension.eqToHom_val]
  dsimp only [lift_b, ab]
  simp only [Category.assoc]
  rw [← hcy]
  have hg_r : (yonedaGrp.obj T).map (ψ'.1 ≫ lift_b_orig).base.op gb = ga' := by
    change (yonedaGrp.obj T).map (ψ'.1.base ≫ lift_b_orig.base).op gb = ga'
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (congrArg _ hgy).trans hga'
  have hg_l : (yonedaGrp.obj T).map (lift_a_orig ≫ ψ.1).base.op gb = ga' := by
    change (yonedaGrp.obj T).map (lift_a_orig.base ≫ ψ.1.base).op gb = ga'
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (congrArg _ hga).trans hgx
  have h1 : act.totalMap ψ'.1 hga' ≫ act.totalMap lift_b_orig hgy =
      act.totalMap (ψ'.1 ≫ lift_b_orig) hg_r :=
    (act.totalMap_comp ψ'.1 lift_b_orig hga' hgy hg_r).symm
  have h2 : act.totalMap (ψ'.1 ≫ lift_b_orig) hg_r =
      act.totalMap (lift_a_orig ≫ ψ.1) hg_l :=
    act.totalMap_congr hfac_orig hg_r hg_l
  have h3 : act.totalMap (lift_a_orig ≫ ψ.1) hg_l =
      act.totalMap lift_a_orig hgx ≫ act.totalMap ψ.1 hga :=
    act.totalMap_comp lift_a_orig ψ.1 hgx hga hg_l
  have hR : act.totalMap ψ'.1 hga' ≫ act.totalMap lift_b_orig hgy =
      act.totalMap lift_a_orig hgx ≫ act.totalMap ψ.1 hga :=
    h1.trans (h2.trans h3)
  have hgoal :
      eqToHom (congrArg Subtype.val ha_eq) ≫
          act.totalMap ψ'.1 hga' ≫ act.totalMap lift_b_orig hgy =
        eqToHom (congrArg Subtype.val ha_eq) ≫
          act.totalMap lift_a_orig hgx ≫ act.totalMap ψ.1 hga :=
    congrArg (eqToHom (congrArg Subtype.val ha_eq) ≫ ·) hR
  have hL :
      eqToHom (congrArg Subtype.val ha_eq) ≫
          act.totalMap lift_a_orig hgx ≫ act.totalMap ψ.1 hga =
        Eq.mp (congrArg (fun c => ((SliceExtension.pull h).obj (act.fiberObj a ga)).1 ⟶
            Subtype.val c) (SliceExtension.mk_eta (act.fiberObj a ga)))
          (Pseudofunctor.CoGrothendieck.cartesianLift
            ((SliceExtension.base_eq (act.fiberObj a ga)).symm ▸ (act.fiberObj a ga).1.fiber)
            (Over.homMk h rfl : Over.mk (h ≫ SliceExtension.g (act.fiberObj a ga)) ⟶
              Over.mk (SliceExtension.g (act.fiberObj a ga)))) ≫
          act.totalMap ψ.1 hga := by
    dsimp only [lift_a_orig]
    rw [hcx]
    have hcancel : ∀ {x y z w : Pseudofunctor.CoGrothendieck F} (e : x = y)
        (f : x ⟶ z) (g : z ⟶ w), eqToHom e ≫ (eqToHom e.symm ≫ f) ≫ g = f ≫ g := by
      intro x y z w e f g; subst e; simp
    exact hcancel _ _ _
  exact (hgoal.trans hL).symm






end HodgeAtoms
