module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.alg_space_transport_stack_points
public import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.alg_space_transport_alg_point_public.stackToAlgSpacePoint
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The square relating the point transport with a map of presheaves commutes: transporting an
A-stack point to an A-point and then mapping along `q` agrees with first mapping the stack point
along `q` and then transporting the resulting scheme-stack point to a point of `T`. -/
@[blueprint "HodgeAtoms.Stack.stackToAlgSpacePoint_map"]
theorem stackToAlgSpacePoint_map {T : Scheme.{u}} (A : AlgSpace.{u})
    (q : A.obj ⟶ yoneda.obj T)
    (x : dmFiniteTypeProperStacks.points (ofAlgSpace A)) :
    Points.map q (stackToAlgSpacePoint A x) =
      stackToAlgSpacePoint (AlgSpace.ofScheme.obj T)
        (stackPointsMap (X := ofAlgSpace A) (Y := schemeStack T)
          (ofPresheafHom q) x) := by
  induction x using Quot.ind with
  | _ a =>
    rcases a with ⟨S, hS, M⟩
    rw [stackToAlgSpacePoint_mk, Points.map_mk]
    rw [stackPointsMap_apply (A := A) (T := T) q S hS M]
    rw [stackToAlgSpacePoint_schemeStack_mk]
    apply Points.sound
    refine ⟨S, hS, 𝟙 S, 𝟙 S, ?_⟩
    simp only [CategoryTheory.Functor.map_id]
    rfl

end HodgeAtoms.Stack
