module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- One actual connected component of a fixed stack and its equivariant closed
inclusion into the original stack. The fixing is part of the equivariant map. -/
@[blueprint "fixed_component_localization_inclusion"]
structure FixedComponentLocalizationInclusion {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {L : StackOver (Spec (CommRingCat.of k))}
    (ev : StackOver.Hom L X.toStackOver) (c : ConnectedComponents (StackPoints L.X)) where
  stack : FppfSliceStack (Spec (CommRingCat.of k))
  isDM : IsSeparatedDMFiniteType (OnBase stack)
  component : StackOver.Hom (OnBase stack) L
  isComponent : IsStackConnectedComponentInclusion component.left c
  equivariant : (trivialCoherentAction (yonedaGrp.obj
    (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) stack.val).action ⟶ X.action.action
  overEvaluation :
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let i := coherentActionUnderlyingMap T stack (trivialCoherentAction (yonedaGrp.obj T) stack.val)
      X.stack X.action equivariant
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (OnBase stack).X.toSchPseudofunctor) (G := X.toStackOver.X.toSchPseudofunctor))
      i.left (component.left.vcomp ev.left)
  closed :
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    IsClosedImmersion (coherentActionUnderlyingMap T stack
      (trivialCoherentAction (yonedaGrp.obj T) stack.val) X.stack X.action equivariant).left
  proper :
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    IsProperMorphismDMStacks isDM X.isDM (coherentActionUnderlyingMap T stack
      (trivialCoherentAction (yonedaGrp.obj T) stack.val) X.stack X.action equivariant)

end HodgeAtoms.Stack
