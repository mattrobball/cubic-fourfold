module


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The scheme point map in the realization bundle is the canonical `StackPoints` map. -/
theorem dmFiniteTypeProperStacks_pointOfScheme {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack T) X) (s : T) :
    dmFiniteTypeProperStacks.pointOfScheme X T p s = StackPoints.ofScheme p s := by rfl

/-- The realization bundle uses the native `StackPoints` topology on stack points. -/
theorem dmFiniteTypeProperStacks_pointsTopology (X : StackInGroupoids.{u}) :
    dmFiniteTypeProperStacks.pointsTopology X = StackPoints.instTopologicalSpace X := by rfl

/-- The point-set carrier of the realization bundle is the quotient of field-valued stack points. -/
@[blueprint "dm_realization_v1_points_eq_stack_points"]
theorem dmFiniteTypeProperStacks_points_eq_stackPoints (X : StackInGroupoids.{u}) :
    dmFiniteTypeProperStacks.points X = StackPoints X := rfl

end HodgeAtoms.Stack
