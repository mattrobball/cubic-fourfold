module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
public import Mathlib.Topology.Irreducible
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Irreducibility of the point space of an algebraic space admitting a whole-support
integral closed substack: the inclusion of the integral closed substack `W` induces a
surjection on point spaces, so the point space of `X` is the point space of `W`, which is
irreducible because `W` is integral. -/
@[blueprint "generically_finite_image.chow_fiber_main_component.main_component_irreducible"]
theorem chowFiberMainComponent_mainComponentIrreducible {S : Scheme.{u}}
    {X : Over (AlgSpace.ofScheme.obj S)}
    (W : IntegralClosedSubstack (StackOver.ofAlgSpace X))
    (hW_top : Function.Surjective W.W.pointsMap) :
    IsIrreducible (Set.univ : Set (Points X.left.obj)) := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace X).X) :=
    dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace X).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace X.left)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace X.left)
  haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  have hcont : Continuous W.W.pointsMap := W.W.pointsMap_embedding.continuous
  have hStack :
      IrreducibleSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace X).X) :=
    Function.Surjective.irreducibleSpace hcont hW_top
  obtain ⟨e, -⟩ := points_space_agreement_homeomorph X.left
  haveI : IrreducibleSpace (Points X.left.obj) :=
    (Homeomorph.irreducibleSpace_iff e).mpr hStack
  exact IrreducibleSpace.isIrreducible_univ _

end HodgeAtoms.Stack
