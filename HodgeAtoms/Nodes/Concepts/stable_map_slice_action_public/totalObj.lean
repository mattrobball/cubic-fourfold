module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.GroupPresheafSliceAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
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



/-- A group point over the base of an object acts on its fiber coordinate in the
contravariant Grothendieck construction, while keeping that base. -/
@[blueprint "HodgeAtoms.StrictSliceGroupAction.totalObj"]
def GroupPresheafSliceAction.totalObj {C : Type v} [Category.{u, v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{u}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : GroupPresheafSliceAction G F) (a : Pseudofunctor.CoGrothendieck F)
    (g : G.obj (op a.base)) :
    Pseudofunctor.CoGrothendieck F :=
  ⟨a.base, ((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ g).asHom).toFunctor.obj a.fiber⟩

/-- Action of a `GroupPresheafSliceAction` on morphisms of the total category `CoGrothendieck F`. -/
@[blueprint "HodgeAtoms.StrictSliceGroupAction.totalMap"]
def GroupPresheafSliceAction.totalMap {C : Type v} [Category.{u, v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{u}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : GroupPresheafSliceAction G F) {a b : Pseudofunctor.CoGrothendieck F} (α : a ⟶ b)
    {ga : G.obj (op a.base)} {gb : G.obj (op b.base)}
    (hga : G.map α.base.op gb = ga) :
    act.totalObj a ga ⟶ act.totalObj b gb where
  base := α.base
  fiber :=
    ((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ ga).asHom).toFunctor.map α.fiber ≫
      eqToHom (by
        have h := congrArg (fun H => H.obj b.fiber) (act.act_pull α.base gb)
        rw [hga] at h
        exact h.symm)















end HodgeAtoms
