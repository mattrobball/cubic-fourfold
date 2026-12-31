module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiber_pull_obj
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.totalObj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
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












/-- Acting on the chosen Cartesian lift at an object of a `totalProj F` fiber equals the
pullback comparison from the acted pullback to the pullback of the acted object, followed by
the chosen lift at that acted object. -/
theorem StrictSliceGroupAction.fiber_cart {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F) {V V' : Scheme.{u}} (h : V' ⟶ V)
    (a : (totalProj F).Fiber V)
    (g : (yonedaGrp.obj T).obj (op a.1.base))
    (g' : (yonedaGrp.obj T).obj (op ((SliceExtension.pull h).obj a).1.base))
    (hg : (yonedaGrp.obj T).map
        (Over.homMk (h ≫ eqToHom a.2.symm) (by
          rcases a with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
          change U = V at hleft
          subst U
          change (h ≫ eqToHom (rfl : V = V)) ≫ fU = h ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
        ((SliceExtension.pull h).obj a).1.base ⟶ a.1.base).op g = g') :
    let ax := act.fiberObj a g
    let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
    let f_act : Over.mk (h ≫ SliceExtension.g ax) ⟶ Over.mk (SliceExtension.g ax) := Over.homMk h rfl
    let lift_a : ((SliceExtension.pull h).obj a).1 ⟶ a.1 :=
      Eq.mp (congrArg (fun b => ((SliceExtension.pull h).obj a).1 ⟶ Subtype.val b)
        (SliceExtension.mk_eta a))
        (Pseudofunctor.CoGrothendieck.cartesianLift
          ((SliceExtension.base_eq a).symm ▸ a.1.fiber) f)
    let lift_act : ((SliceExtension.pull h).obj ax).1 ⟶ ax.1 :=
      Eq.mp (congrArg (fun b => ((SliceExtension.pull h).obj ax).1 ⟶ Subtype.val b)
        (SliceExtension.mk_eta ax))
        (Pseudofunctor.CoGrothendieck.cartesianLift
          ((SliceExtension.base_eq ax).symm ▸ ax.1.fiber) f_act)
    ∃ (hgl : (yonedaGrp.obj T).map lift_a.base.op g = g'),
      act.totalMap lift_a hgl =
        eqToHom (congrArg Subtype.val (act.fiber_pull_obj h a g g' hg)).symm ≫ lift_act := by
  rcases a with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
  change U = V at hleft
  subst U
  have hmor :
      (Over.homMk (h ≫ eqToHom (rfl : V = V).symm) (by
        change (h ≫ eqToHom (rfl : V = V)) ≫ fU = h ≫ fU
        rw [eqToHom_refl, Category.comp_id]) :
        Over.mk (h ≫ fU) ⟶ Over.mk fU) =
      (Over.homMk h rfl : Over.mk (h ≫ fU) ⟶ Over.mk fU) := by
    apply Over.OverMorphism.ext
    change h ≫ eqToHom (rfl : V = V) = h
    rw [eqToHom_refl, Category.comp_id]
  have hgl : (yonedaGrp.obj T).map (Over.homMk h rfl : Over.mk (h ≫ fU) ⟶ Over.mk fU).op g = g' := by
    rw [← hmor]
    exact hg
  refine ⟨hgl, ?_⟩
  have hcl := act.totalMap_cartesianLift (Over.homMk h rfl : Over.mk (h ≫ fU) ⟶ Over.mk fU) ξ g
  cases hgl
  exact hcl







end HodgeAtoms
