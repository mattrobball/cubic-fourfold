module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.StrictSliceGroupAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.totalObj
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







/- Scheme-slice specialization of `GroupPresheafSliceAction` to the group presheaf of points. -/










/-- Equal arrows in the contravariant Grothendieck construction, with the same compatible
group points at source and target, have equal images under `act.totalMap`. -/
theorem StrictSliceGroupAction.totalMap_congr {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F) {a b : Pseudofunctor.CoGrothendieck F}
    {α β : a ⟶ b} (h : α = β)
    {ga : (yonedaGrp.obj T).obj (op a.base)}
    {gb : (yonedaGrp.obj T).obj (op b.base)}
    (hα : (yonedaGrp.obj T).map α.base.op gb = ga)
    (hβ : (yonedaGrp.obj T).map β.base.op gb = ga) :
    act.totalMap α hα = act.totalMap β hβ := by
  subst h
  rfl









end HodgeAtoms
