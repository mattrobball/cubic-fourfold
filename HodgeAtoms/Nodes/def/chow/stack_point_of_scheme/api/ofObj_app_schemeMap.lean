module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The point at `t` of the object that `r : h_U ⟶ X` assigns to `h : L ⟶ U` is the point of
`r` at `h t`. -/
@[blueprint "stack_point_of_obj_app_scheme_map"]
theorem StackPoints.ofObj_app_schemeMap {U : Scheme.{u}} {X : StackInGroupoids.{u}}
    (r : StackInGroupoids.Hom (schemeStack U) X) {L : Scheme.{u}} (h : L ⟶ U) (t : L) :
    StackPoints.ofObj ((r.app ⟨op L⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (L ⟶ U)) from ⟨⟨h⟩⟩)) t =
      StackPoints.ofScheme r (h t) := by
  rw [StackPoints.ofScheme_eq_ofObj]
  have hpt := stackPoints_ofObj_pointTrans
    ((r.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
    (show (schemeStack U).toSchPseudofunctor.obj (.mk (op L)) from ⟨⟨h⟩⟩) t
  rw [← hpt]
  apply coarseGenericPoint_eq_of_iso _ _
  have hA : ((schemeStack U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) =
      (show ULift.{u + 1} (Discrete (L ⟶ U)) from ⟨⟨h⟩⟩) := by
    apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj U) (op L)).injective
    show (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op L))
        (((CategoryTheory.Pseudofunctor.ofPresheaf (yoneda.obj U)).map
          h.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) = _
    exact (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
      h.op.toLoc _).trans (by
        show (yoneda.obj U).map h.op (𝟙 U) = h
        simp)
  have hB : ((pointTrans X.toSchPseudofunctor U
      ((r.app ⟨op U⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))).app
      ⟨op L⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (L ⟶ U)) from ⟨⟨h⟩⟩) =
      (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
        ((r.app ⟨op U⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := rfl
  rw [hB, ← hA]
  exact (Cat.Hom.toNatIso (r.naturality h.op.toLoc)).app _

end HodgeAtoms.Stack
