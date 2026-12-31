module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.totalObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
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








/-- An element of `G` at the slice base of an object in the fiber of `totalProj F` over
`V` acts on its fiber coordinate, retaining its slice base and its identification over `V`. -/
@[blueprint "HodgeAtoms.StrictSliceGroupAction.fiberObj"]
def GroupPresheafSliceAction.fiberObj {C : Type v} [Category.{u, v} C] {S : C}
    {G : (Over S)ᵒᵖ ⥤ GrpCat.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : GroupPresheafSliceAction G F) {V : C}
    (a : (totalProj F).Fiber V) (g : G.obj (op a.1.base)) :
    (totalProj F).Fiber V :=
  ⟨act.totalObj a.1 g, a.2⟩











end HodgeAtoms
