module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A proper morphism of Deligne--Mumford stacks over a base scheme induces a
specializing map on point spaces: properness gives a closed map on points
(`proper_morphism_dm_stacks_points_closed`), and closed maps are specializing
(`IsClosedMap.specializingMap`). Step of
`cartesian_generic_fibre_lift_specialization`. -/
@[blueprint "proper_morphism_dm_stacks_specializingMap"]
theorem specializingMap_stackPointsMap_of_isProper {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (q : StackOver.Hom X Y)
    (hq : IsProperMorphismDMStacks hX hY q) :
    @SpecializingMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _) (stackPointsMap q.left) :=
  @IsClosedMap.specializingMap
    (dmFiniteTypeProperStacks.points X.X)
    (dmFiniteTypeProperStacks.points Y.X)
    (dmFiniteTypeProperStacks.pointsTopology X.X)
    (dmFiniteTypeProperStacks.pointsTopology Y.X)
    (stackPointsMap q.left)
    (isClosedMap_stackPointsMap_of_isProper hX hY q hq)

end HodgeAtoms.Stack
