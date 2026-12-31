module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.fixed_labels_action.api
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber

/-!
# Arrows from a translate, in the total category of an action
-/

public section

open CategoryTheory Opposite
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms

/-- Let a group presheaf act on `F`. An arrow in the fibre over `U` from the translate of `y` by a
label `m` to `y` is an arrow of the total category from `y` to itself over `m`. -/
theorem exists_loop_of_translate {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{r}}
    (act : LocallyDiscrete (Grothendieck (deloopedPresheaf G)) ⥤ᵖ Cat.{w, z}) (U : C)
    (m : G.singleObjSection.toFunctor.obj (op U) ⟶ G.singleObjSection.toFunctor.obj (op U))
    (y : act.obj ⟨G.singleObjSection.toFunctor.obj (op U)⟩)
    (f : (act.map ⟨m⟩).toFunctor.obj y ⟶ y) :
    ∃ n : (actionFiberInclusion (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act)
          ⟨act, rfl⟩ U).obj y ⟶
        (actionFiberInclusion (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act)
          ⟨act, rfl⟩ U).obj y,
      n.base = eqToHom (actionFiberInclusion_obj_base
          (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act) ⟨act, rfl⟩ U y) ≫ m ≫
        eqToHom (actionFiberInclusion_obj_base
          (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act) ⟨act, rfl⟩ U y).symm := by
  refine ⟨(⟨m, f⟩ : (⟨_, y⟩ : act.Grothendieck) ⟶ ⟨_, y⟩), ?_⟩
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end HodgeAtoms
