module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.GroupPresheafSliceAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r v






/-- Compatibility of a strict fiber action with the pseudofunctor's composition comparison. -/
@[blueprint "group_presheaf_slice_action_mapComp"]
theorem GroupPresheafSliceAction.act_mapComp
    {C : Type v} [Category.{u, v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{u}} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : GroupPresheafSliceAction G F) :
    ∀ {U'' U' U : C} (a : U' ⟶ U) (b : U'' ⟶ U')
      (g : G.obj (op U)) (ξ : F.obj ⟨op U⟩),
    ((act.fiberAction_V U'' ▸
        (act.fiberAction U'').ρ (G.map (b ≫ a).op g)).asHom).toFunctor.map
        ((F.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app ξ) =
      eqToHom (by
        have h1 := congrArg (fun H => H.obj ξ) (act.act_pull a g)
        have h2 := congrArg (fun H => H.obj ((F.map a.op.toLoc).toFunctor.obj ξ))
          (act.act_pull b (G.map a.op g))
        have h3 := congrArg ((F.map b.op.toLoc).toFunctor.obj) h1
        have h4 : G.map b.op (G.map a.op g) = G.map (b ≫ a).op g := by
          simp [op_comp]
        rw [h4] at h2
        exact h2.symm.trans h3.symm) ≫
      (F.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app
        (((act.fiberAction_V U ▸ (act.fiberAction U).ρ g).asHom).toFunctor.obj ξ) ≫
      eqToHom (congrArg (fun H => H.obj ξ) (act.act_pull (b ≫ a) g)) := by
  intro U'' U' U a b g ξ
  exact act.mapComp_coherence a b g ξ

/- Scheme-slice specialization of `GroupPresheafSliceAction` to the group presheaf of points. -/



















end HodgeAtoms
