module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.StrictSliceGroupAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiberObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pull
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











/-- For a strict action of a group scheme `T` on a slice pseudofunctor `F`, pullback of an
acted object in a `totalProj F` fiber equals the action on the pulled-back object by the
restriction of the original `T`-point along the canonical slice-base map. -/
theorem StrictSliceGroupAction.fiber_pull_obj {S : Scheme.{u}} {T : Grp (Over S)}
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
    (SliceExtension.pull h).obj (act.fiberObj a g) =
      act.fiberObj ((SliceExtension.pull h).obj a) g' := by
  rcases a with ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩
  change U = V at hleft
  subst U
  apply Subtype.ext
  apply Pseudofunctor.CoGrothendieck.ext
  · rfl
  · have hmor :
        (Over.homMk (h ≫ eqToHom (rfl : V = V).symm) (by
          change (h ≫ eqToHom (rfl : V = V)) ≫ fU = h ≫ fU
          rw [eqToHom_refl, Category.comp_id]) :
          Over.mk (h ≫ fU) ⟶ Over.mk fU) =
        (Over.homMk h rfl : Over.mk (h ≫ fU) ⟶ Over.mk fU) := by
      apply Over.OverMorphism.ext
      change h ≫ eqToHom (rfl : V = V) = h
      rw [eqToHom_refl, Category.comp_id]
    have hg' : (yonedaGrp.obj T).map (Over.homMk h rfl : Over.mk (h ≫ fU) ⟶ Over.mk fU).op g =
        g' := by
      rw [← hmor]
      exact hg
    have hpull := congrArg (fun H => H.obj ξ)
      (act.act_pull (Over.homMk h rfl : Over.mk (h ≫ fU) ⟶ Over.mk fU) g)
    rw [hg'] at hpull
    exact heq_of_eq hpull








end HodgeAtoms
