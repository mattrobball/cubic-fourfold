module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_points_conservative.sieve_criterion
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber

/-!
# Geometric points of a stack form a conservative family

The family of site points whose fiber functors are naturally isomorphic to geometric-point
lift functors on the category of étale algebraic spaces over a stack in groupoids is
conservative (SGA 4, Exposé IV, Proposition 6.5(a)).
-/

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The family of site points whose fiber functors on étale algebraic spaces over `X` are
naturally isomorphic to geometric-point lift functors is conservative. -/
@[blueprint "stack_etale_geometric_points_conservative"]
theorem geometricPoints_conservative {X : StackInGroupoids.{u}} :
    ObjectProperty.IsConservativeFamilyOfPoints
      (fun p : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor) =>
        ∃ x : GeometricPoint X, Nonempty (p.fiber ≅ geometricPointEtaleFiber x.point)) :=
  ObjectProperty.IsConservativeFamilyOfPoints.mk' fun {V} S hS => by
  refine sieve_criterion S fun p hp t => ?_
  obtain ⟨W, f, hf, y, rfl⟩ := hS ⟨p, hp⟩ t
  exact ⟨W, f, hf, y, rfl⟩

end HodgeAtoms.Stack
