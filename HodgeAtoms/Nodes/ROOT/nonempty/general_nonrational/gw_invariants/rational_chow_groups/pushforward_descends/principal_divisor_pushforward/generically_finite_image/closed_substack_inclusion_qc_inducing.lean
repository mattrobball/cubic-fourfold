module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

@[expose] public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The point map of the base change of a closed substack inclusion is inducing. -/
@[blueprint "closed_substack_inclusion_qc_inducing"]
theorem closedSubstack_inclusionOver_qc_inducing
    {B : Scheme.{u}} {X : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : ClosedSubstack X.X)
    (hZ : IsDeligneMumford (Z.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.toStackOver X))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X.X) : @Topology.IsInducing _ _
      (dmFiniteTypeProperStacks.pointsTopology
        (twoFibreProductStack (Z.inclusionOver X).left t))
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack T))
      (Classical.choose (points_map_continuous
        (X := twoFibreProductStack (Z.inclusionOver X).left t)
        (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (Z.inclusionOver X).left t))) := by
  let ι : StackInGroupoids.Hom Z.toStack X.X := (Z.inclusionOver X).left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (twoFibreProductStack ι t)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (twoFibreProductStack (Z.inclusionOver X).left t)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have hι : IsClosedImmersion (X := Z.toStack) (Y := X.X) ι := by
    change IsClosedImmersion (X := Z.toStack) (Y := X.X) (Z.inclusionOver X).left
    exact Z.isClosedImmersion
  obtain ⟨U_T, j, ψ, eT, hj, hfac⟩ :=
    closedInclusion_fibFactor ι hι T t
  exact hfac ▸
    eT.isInducing.comp (hj.isClosedEmbedding.isInducing.comp ψ.symm.isInducing)

end HodgeAtoms.Stack
