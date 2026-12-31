module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Data.FunLike.Fintype
import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.GroupTheory.Finiteness

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r v

/-- Composition coherence for a group action on the fibers of a category-valued pseudofunctor. -/
@[blueprint "group_presheaf_slice_action_comp_coherence"]
def GroupPresheafSliceActionCompCoherence {C : Type v} [Category.{u, v} C]
    (G : Cᵒᵖ ⥤ GrpCat.{u}) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (fiberAction : ∀ (U : C), Action Cat.{u, u + 1} (G.obj (op U)))
    (fiberAction_V : ∀ (U : C), (fiberAction U).V = F.obj ⟨op U⟩)
    (act_pull : ∀ {U' U : C} (a : U' ⟶ U) (g : G.obj (op U)),
      ((fiberAction_V U ▸ (fiberAction U).ρ g).asHom).toFunctor ⋙
          (F.map a.op.toLoc).toFunctor =
        (F.map a.op.toLoc).toFunctor ⋙
          ((fiberAction_V U' ▸ (fiberAction U').ρ (G.map a.op g)).asHom).toFunctor) : Prop :=
  ∀ {U'' U' U : C} (a : U' ⟶ U) (b : U'' ⟶ U')
      (g : G.obj (op U)) (ξ : F.obj ⟨op U⟩),
    ((fiberAction_V U'' ▸ (fiberAction U'').ρ (G.map (b ≫ a).op g)).asHom).toFunctor.map
        ((F.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app ξ) =
      eqToHom (by
        have h1 := congrArg (fun H => H.obj ξ) (act_pull a g)
        have h2 := congrArg (fun H => H.obj ((F.map a.op.toLoc).toFunctor.obj ξ))
          (act_pull b (G.map a.op g))
        have h3 := congrArg ((F.map b.op.toLoc).toFunctor.obj) h1
        have h4 : G.map b.op (G.map a.op g) = G.map (b ≫ a).op g := by
          simp [op_comp]
        rw [h4] at h2
        exact h2.symm.trans h3.symm) ≫
      (F.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app
        (((fiberAction_V U ▸ (fiberAction U).ρ g).asHom).toFunctor.obj ξ) ≫
      eqToHom (congrArg (fun H => H.obj ξ) (act_pull (b ≫ a) g))






/- Scheme-slice specialization of `GroupPresheafSliceAction` to the group presheaf of points. -/



















end HodgeAtoms
