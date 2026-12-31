module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiberObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
public import Mathlib.CategoryTheory.Groupoid.Discrete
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









/-- In the fiber of `totalProj F` over `V`, a morphism and compatible elements of `G` at its
source and target slice bases are sent to the morphism induced by `totalMap`; the base arrow is
unchanged, so the result remains in that projection fiber. -/
@[blueprint "HodgeAtoms.StrictSliceGroupAction.fiberMap"]
def GroupPresheafSliceAction.fiberMap {C : Type v} [Category.{u, v} C] {S : C}
    {G : (Over S)ᵒᵖ ⥤ GrpCat.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : GroupPresheafSliceAction G F) {V : C}
    {a b : (totalProj F).Fiber V} (ψ : a ⟶ b)
    {ga : G.obj (op a.1.base)}
    {gb : G.obj (op b.1.base)}
    (hga : G.map ψ.1.base.op gb = ga) :
    act.fiberObj a ga ⟶ act.fiberObj b gb :=
  ⟨act.totalMap ψ.1 hga, by
    rcases a with ⟨⟨⟨Ua, ⟨⟨⟩⟩, fa⟩, ξa⟩, ha⟩
    rcases b with ⟨⟨⟨Ub, ⟨⟨⟩⟩, fb⟩, ξb⟩, hb⟩
    change Ua = V at ha
    change Ub = V at hb
    subst Ua; subst Ub
    have h : (totalProj F).map (act.totalMap ψ.1 hga) =
        (𝟙 V : (totalProj F).obj (act.totalObj ⟨⟨V, ⟨⟨⟩⟩, fa⟩, ξa⟩ ga) ⟶
          (totalProj F).obj (act.totalObj ⟨⟨V, ⟨⟨⟩⟩, fb⟩, ξb⟩ gb)) :=
      (@CategoryTheory.IsHomLift.eq_of_isHomLift _ _ _ _ (totalProj F)
        ⟨⟨V, ⟨⟨⟩⟩, fa⟩, ξa⟩ ⟨⟨V, ⟨⟨⟩⟩, fb⟩, ξb⟩ (𝟙 V) ψ.1 ψ.2).symm
    have hSelf : (totalProj F).IsHomLift
        ((totalProj F).map (act.totalMap ψ.1 hga)) (act.totalMap ψ.1 hga) := inferInstance
    exact Eq.mpr
      (congrArg (fun f => (totalProj F).IsHomLift f (act.totalMap ψ.1 hga)) h.symm) hSelf⟩










end HodgeAtoms
