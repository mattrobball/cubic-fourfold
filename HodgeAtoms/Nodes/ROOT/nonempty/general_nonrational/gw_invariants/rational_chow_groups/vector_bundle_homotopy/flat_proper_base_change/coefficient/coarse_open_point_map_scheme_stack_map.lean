module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point

import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The coarse point map of a presheaf morphism `jB` on a scheme-stack point:
the coarse image of the point of `schemeStack S` induced by `f : S ⟶ B` at `s`
under `ofPresheafHom jB` is the point of the presheaf `M` induced by `jB` on the
scheme point `schemePoint B (f s)`. Step of
`genericChartCoarseOpenAtlasRestrict_exists`. -/
@[blueprint "coarse_open_point_map_scheme_stack_map"]
theorem coarseOpenPointMap_schemeStackMap_ofPresheafHom {B S : Scheme.{u}}
    {M : SchemePresheaf.{u}} (jB : yoneda.obj B ⟶ M) (f : S ⟶ B) (s : S) :
    coarseOpenPointMap (ofPresheafHom jB)
        (StackPoints.ofScheme (schemeStackMap f) s) =
      Points.map jB (schemePoint B (f s)) := by
  let L := S.residueField s
  let a := S.fromSpecResidueField s
  have hPt : Points.mk ⟨Spec L, IsSpecOfField.ofSpec L (Field.toIsField _), a ≫ f⟩ =
      schemePoint B (f s) := by
    rw [schemePoint_eq]
    apply Points.sound
    refine ⟨Spec L, IsSpecOfField.ofSpec L (Field.toIsField _), 𝟙 _,
      Spec.map (f.residueFieldMap s), ?_⟩
    change 𝟙 (Spec L) ≫ (a ≫ f) =
      Spec.map (f.residueFieldMap s) ≫ B.fromSpecResidueField (f s)
    simp [a]
  let x : StackFieldPoint (schemeStack B).toSchPseudofunctor :=
    ⟨Spec L, IsSpecOfField.ofSpec L (Field.toIsField _),
      ((schemeStack B).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
        (((schemeStackMap f).app ⟨op S⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op S)).symm (𝟙 S)))⟩
  have hx : StackPoints.ofScheme (schemeStackMap f) s = StackPoints.mk x := by
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk, StackPoints.mk_eq_quot_mk]
    rfl
  rw [← hPt, Points.map_mk, hx]
  refine (coarseOpenPointMap_mk (F := schemeStack B) (M := M) (ofPresheafHom jB) x).trans ?_
  have hval : (Pseudofunctor.ofPresheaf.objEquiv (P := M) (op (Spec L)))
      (((Pseudofunctor.ofPresheafMap jB).app ⟨op (Spec L)⟩).toFunctor.obj
        (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).map a.op.toLoc).toFunctor.obj
          (((schemeStackMap f).app ⟨op S⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op S)).symm (𝟙 S))))) =
    jB.app (op (Spec L)) (a ≫ f) := by
    rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    apply congrArg (jB.app (op (Spec L)))
    let y := ((schemeStackMap f).app ⟨op S⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op S)).symm (𝟙 S))
    change (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj B) (op (Spec L)))
      (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).map a.op.toLoc).toFunctor.obj y) =
        a ≫ f
    refine (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj B)
      a.op.toLoc y).trans ?_
    change a ≫ (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj B) (op S)) y = a ≫ f
    dsimp only [y]
    rw [schemeStackMap_app_obj_point f (b := op S), Equiv.apply_symm_apply, Category.id_comp]
  exact congrArg (fun m => Points.mk ⟨Spec L, IsSpecOfField.ofSpec L (Field.toIsField _), m⟩) hval

end HodgeAtoms.Stack
