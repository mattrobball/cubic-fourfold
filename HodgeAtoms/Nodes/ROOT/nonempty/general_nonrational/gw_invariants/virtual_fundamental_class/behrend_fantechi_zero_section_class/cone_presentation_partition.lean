module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- A clopen partition of a stack over a scheme. -/
@[blueprint "HodgeAtoms.Stack.ConePresentationPartition"]
structure ConePresentationPartition {S : Scheme.{u}} (X : StackOver S) (ι : Type v) where
  piece : ι → ClosedSubstack X.X
  isOpen (i : ι) :
    representableOpenImmersion X.X.toSchPseudofunctor
      ((piece i).toStackOver X).X.toSchPseudofunctor ((piece i).inclusionOver X).left
  disjoint : Pairwise (fun i j =>
    Disjoint
      (Set.range (points_map_continuous ((piece i).inclusionOver X).left).choose :
        Set (StackPoints X.X))
      (Set.range (points_map_continuous ((piece j).inclusionOver X).left).choose :
        Set (StackPoints X.X)))
  covers :
    (⋃ i, (Set.range (points_map_continuous ((piece i).inclusionOver X).left).choose :
      Set (StackPoints X.X))) = Set.univ

end HodgeAtoms.Stack
