module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.GroupPresheafSliceActionCompCoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r v





/-- A group presheaf acts strictly on each fiber of a category-valued pseudofunctor: the identity
and multiplication laws hold as equalities of functors. The action commutes with restriction, compatibly with the pseudofunctor's unit and composition
comparisons. -/
@[blueprint "group_presheaf_slice_action"]
structure GroupPresheafSliceAction {C : Type v} [Category.{u, v} C]
    (G : Cᵒᵖ ⥤ GrpCat.{u}) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}) where
  fiberAction : ∀ (U : C), Action Cat.{u, u + 1} ((G).obj (op U))
  fiberAction_V : ∀ (U : C), (fiberAction U).V = F.obj ⟨op U⟩
  act_pull : ∀ {U' U : C} (a : U' ⟶ U) (g : G.obj (op U)),
    ((fiberAction_V U ▸ (fiberAction U).ρ g).asHom).toFunctor ⋙ (F.map a.op.toLoc).toFunctor =
      (F.map a.op.toLoc).toFunctor ⋙
        ((fiberAction_V U' ▸ (fiberAction U').ρ (G.map a.op g)).asHom).toFunctor
  act_mapId : ∀ (U : C) (g : G.obj (op U)) (ξ : F.obj ⟨op U⟩),
    ((fiberAction_V U ▸ (fiberAction U).ρ g).asHom).toFunctor.map
        ((F.mapId ⟨op U⟩).inv.toNatTrans.app ξ) =
      (F.mapId ⟨op U⟩).inv.toNatTrans.app
        (((fiberAction_V U ▸ (fiberAction U).ρ g).asHom).toFunctor.obj ξ) ≫
        eqToHom (by
          have h := congrArg (fun H => H.obj ξ) (act_pull (𝟙 U) g)
          have h1 : G.map (𝟙 U).op g = g := by simp
          rw [h1] at h
          exact h)
  mapComp_coherence :
    GroupPresheafSliceActionCompCoherence G F fiberAction fiberAction_V act_pull


/- Scheme-slice specialization of `GroupPresheafSliceAction` to the group presheaf of points. -/



















end HodgeAtoms
