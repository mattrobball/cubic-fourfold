module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.Topology.Algebra.ProperAction.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

set_option quotPrecheck false in
local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))

/-- A fixed stack `L ⟶ X` of a torus-equivariant stack `X`, as a closed substack of `X` with
the trivial action: a stack equivalent to `L`, and an equivariant map from the trivial action
on it to the action on `X`, over the evaluation map. The fixing isomorphisms are part of the
equivariant map. -/
@[blueprint "fixed_stack_equivariant_inclusion"]
structure FixedStackEquivariantInclusion {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {L : StackOver (Spec (CommRingCat.of k))}
    (ev : StackOver.Hom L X.toStackOver) where
  stack : FppfSliceStack (Spec (CommRingCat.of k))
  isDM : IsSeparatedDMFiniteType (OnBase stack)
  comparison : StackOver.Hom (OnBase stack) L
  isEquivalence : ∀ U : Scheme.{u}ᵒᵖ, (comparison.left.app ⟨U⟩).toFunctor.IsEquivalence
  equivariant : (trivialCoherentAction (yonedaGrp.obj
    (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) stack.val).action ⟶ X.action.action
  overEvaluation :
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let i := coherentActionUnderlyingMap T stack (trivialCoherentAction (yonedaGrp.obj T) stack.val)
      X.stack X.action equivariant
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (OnBase stack).X.toSchPseudofunctor) (G := X.toStackOver.X.toSchPseudofunctor))
      i.left (comparison.left.vcomp ev.left)
  closed :
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    Stack.IsClosedImmersion (coherentActionUnderlyingMap T stack
      (trivialCoherentAction (yonedaGrp.obj T) stack.val) X.stack X.action equivariant).left


namespace TorusObstructionFixedData












end TorusObstructionFixedData

end HodgeAtoms
